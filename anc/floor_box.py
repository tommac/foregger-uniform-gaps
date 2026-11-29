#!/usr/bin/env python3
"""List every nearly decomposable floor-box support of order <= 13, for edge excess 1..10.

    python3 floor_box.py /path/to/ForeggerSolver OUT.jsonl [max_order]

For a suppressed core K (from the campaign's core enumerator, `foregger_dense.py`), a
floor-box support gives every row-column thread length 1 or 3 and every same-colour thread
length 2. Parallel row-column threads between the same two high vertices are interchangeable,
so each such group is either all of length 3, or has exactly one direct edge (two direct edges
would be a repeated entry). Every floor-box support of order <= max_order is built, and kept
if it is nearly decomposable by this file's own test (`nearly_decomposable` below, from
matching theory; it does not use the campaign's predicates).

Profiles: 1 <= h_R, h_C <= s, and h_R + h_C <= 2n - 2(s + 2) at n = max_order (degree-two
reserve); s <= max_order - 3 (Minc). Output: one header line and one record per support.
"""
import itertools
import json
import sys
import time

sys.dont_write_bytecode = True


def has_pm(n, adj, banned_edge=None):
    """Return a perfect matching (row -> col) or None, by augmenting paths."""
    match_c = [-1] * n

    def aug(r, seen):
        for c in adj[r]:
            if (r, c) == banned_edge or seen[c]:
                continue
            seen[c] = True
            if match_c[c] < 0 or aug(match_c[c], seen):
                match_c[c] = r
                return True
        return False

    for r in range(n):
        if not aug(r, [False] * n):
            return None
    m = [0] * n
    for c, r in enumerate(match_c):
        m[r] = c
    return m


def fully_indecomposable(n, edges):
    """n >= 2: connected and every edge in some perfect matching (Dulmage-Mendelsohn:
    with a perfect matching M, an edge rc not in M is allowed iff c and M(r) lie in one
    strongly connected component of the digraph c -> M^-1(c) -> neighbours)."""
    adj = [[] for _ in range(n)]
    for r, c in edges:
        adj[r].append(c)
    m = has_pm(n, adj)
    if m is None:
        return False
    # connectivity of the bipartite graph
    nb = {("r", i): set() for i in range(n)}
    nb.update({("c", j): set() for j in range(n)})
    for r, c in edges:
        nb[("r", r)].add(("c", c))
        nb[("c", c)].add(("r", r))
    seen, st = {("r", 0)}, [("r", 0)]
    while st:
        v = st.pop()
        for w in nb[v]:
            if w not in seen:
                seen.add(w)
                st.append(w)
    if len(seen) != 2 * n:
        return False
    # digraph on rows: r -> r' if r is adjacent to the column matched to r'
    row_of = {m[r]: r for r in range(n)}
    g = [[row_of[c] for c in adj[r] if c != m[r]] for r in range(n)]
    # every edge allowed iff the digraph is strongly connected (connected graph case)
    def reach(src, gr):
        s, st = {src}, [src]
        while st:
            v = st.pop()
            for w in gr[v]:
                if w not in s:
                    s.add(w)
                    st.append(w)
        return s
    rg = [[] for _ in range(n)]
    for v in range(n):
        for w in g[v]:
            rg[w].append(v)
    return len(reach(0, g)) == n and len(reach(0, rg)) == n


def nearly_decomposable(n, edges):
    if not fully_indecomposable(n, edges):
        return False
    es = list(edges)
    return all(not fully_indecomposable(n, es[:k] + es[k + 1:]) for k in range(len(es)))


def main(repo, dst, max_order=13):
    sys.path.insert(0, repo)
    import foregger_dense as fd

    t0 = time.monotonic()
    out = []
    for s in range(1, max_order - 2):
        for hr in range(1, s + 1):
            for hc in range(1, s + 1):
                if hr + hc > 2 * max_order - 2 * (s + 2):
                    continue
                cores = cand = kept = dup = 0
                for shape in fd.enumerate_core_shapes(s, hr, hc):
                    cores += 1
                    inst = fd.core_shape_edge_instances(shape)
                    colors = shape.colors
                    groups = {}
                    ncc = 0
                    for k, (u, v) in enumerate(inst):
                        if colors[u] != colors[v]:
                            groups.setdefault((u, v), []).append(k)
                        elif colors[u] == "C":
                            ncc += 1
                    glist = [groups[g] for g in sorted(groups)]
                    nrc = sum(len(g) for g in glist)
                    for pick in itertools.product((False, True), repeat=len(glist)):
                        order = hr + ncc + nrc - sum(pick)
                        if order > max_order:
                            continue
                        lens = [2] * len(inst)
                        for g, direct in zip(glist, pick):
                            for k in g:
                                lens[k] = 3
                            if direct:
                                lens[g[0]] = 1
                        cand += 1
                        try:
                            sup = fd.support_from_core_shape(shape, tuple(lens))
                        except ValueError:
                            dup += 1
                            continue
                        n = sup.shape[0]
                        assert n == order
                        edges = [(i, j) for i in range(n) for j in range(n) if sup[i, j]]
                        if len(edges) - 2 * n != s:
                            raise AssertionError("excess mismatch")
                        if not nearly_decomposable(n, edges):
                            continue
                        kept += 1
                        out.append({"record_type": "class", "class_index": len(out), "excess": s,
                                    "row_count": hr, "col_count": hc, "order": n,
                                    "edge_count": len(edges), "lengths": lens,
                                    "support_rows": ["".join(str(int(v)) for v in row) for row in sup]})
                print(f"s={s} ({hr},{hc}) cores={cores} candidates={cand} repeated_entry={dup} "
                      f"nearly_decomposable={kept} t={time.monotonic() - t0:.0f}s", flush=True)
    with open(dst, "w") as f:
        f.write(json.dumps({"record_type": "header", "exact_isomorphism_class_count": len(out),
                            "order_cap": max_order}) + "\n")
        for r in out:
            f.write(json.dumps(r, separators=(",", ":")) + "\n")
    print(f"floor-box supports, nearly decomposable, order <= {max_order}: {len(out)}")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 13)
