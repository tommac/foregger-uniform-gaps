#!/usr/bin/env python3
"""Check supports structurally and write their doubly stochastic faces.

    python3 prepare_faces.py CLASSES.jsonl faces.txt [--skip I,J,...]

With --skip, the listed class indices are checked but not written to faces.txt.

CLASSES.jsonl has one header record and one record per support, each with its 0/1 pattern as
`support_rows`. For every support this script recomputes, from the pattern alone:

  * the order n, the number of edges and the edge excess s = |E| - 2n;
  * all perfect matchings (and compares their number with the record, if recorded);
  * full indecomposability (connected, and every edge lies in a perfect matching);
  * near decomposability (removing any single edge destroys full indecomposability);
  * the dimension |E| - 2n + 1 of the face of doubly stochastic matrices on the support.

It then parametrizes that face by exact rational row reduction: a set of d free edges
x_1..x_d, and for every edge e an affine form  D*a_e = c_e0 + sum_k c_ek x_k  with integer
coefficients and a common denominator D. Each free variable is itself an entry, so the
face lies in [0,1]^d. The faces are written to faces.txt for certify_faces.c.

Standard library only.
"""
import json
import sys
from fractions import Fraction
from math import lcm


def perfect_matchings(n, adj):
    """All perfect matchings, as tuples m with m[row] = column."""
    out, used, cur = [], [False] * n, [0] * n

    def go(r):
        if r == n:
            out.append(tuple(cur))
            return
        for c in adj[r]:
            if not used[c]:
                used[c] = True
                cur[r] = c
                go(r + 1)
                used[c] = False

    go(0)
    return out


def connected(n, edges):
    nbr = {("r", i): [] for i in range(n)}
    nbr.update({("c", j): [] for j in range(n)})
    for i, j in edges:
        nbr[("r", i)].append(("c", j))
        nbr[("c", j)].append(("r", i))
    seen, stack = {("r", 0)}, [("r", 0)]
    while stack:
        v = stack.pop()
        for w in nbr[v]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == 2 * n


def fully_indecomposable(n, edges):
    if n == 1:
        return len(edges) == 1, [(0,)] if edges else []
    adj = [[] for _ in range(n)]
    for i, j in edges:
        adj[i].append(j)
    pms = perfect_matchings(n, adj)
    covered = {(r, m[r]) for m in pms for r in range(n)}
    return connected(n, edges) and covered == set(edges), pms


def parametrize(n, edges):
    """Row-reduce the 2n row/column-sum equations over Q. Returns (free edge indices,
    integer forms, D): D * a_e = forms[e][0] + sum_k forms[e][k+1] * x_k."""
    m = len(edges)
    rows = []
    for i in range(n):
        rows.append([Fraction(1 if e[0] == i else 0) for e in edges] + [Fraction(1)])
    for j in range(n):
        rows.append([Fraction(1 if e[1] == j else 0) for e in edges] + [Fraction(1)])
    pivots, r = [], 0
    for col in range(m):
        p = next((k for k in range(r, len(rows)) if rows[k][col] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = 1 / rows[r][col]
        rows[r] = [v * inv for v in rows[r]]
        for k in range(len(rows)):
            if k != r and rows[k][col] != 0:
                f = rows[k][col]
                rows[k] = [a - f * b for a, b in zip(rows[k], rows[r])]
        pivots.append(col)
        r += 1
    assert all(all(v == 0 for v in row) for row in rows[r:]), "inconsistent sums"
    free = [c for c in range(m) if c not in pivots]
    exprs = [None] * m
    for k, col in enumerate(free):
        exprs[col] = [Fraction(0)] + [Fraction(1 if t == k else 0) for t in range(len(free))]
    for k, col in enumerate(pivots):
        exprs[col] = [rows[k][m]] + [-rows[k][f] for f in free]
    D = lcm(*[v.denominator for ex in exprs for v in ex])
    forms = [[int(v * D) for v in ex] for ex in exprs]
    return free, forms, D


def main(src, dst, skip=()):
    recs = [json.loads(line) for line in open(src) if line.strip()]
    header = [r for r in recs if r["record_type"] == "header"]
    classes = [r for r in recs if r["record_type"] == "class"]
    assert len(header) == 1 and len(classes) == header[0]["exact_isomorphism_class_count"]
    out = [f"{len([r for r in classes if r['class_index'] not in skip])}"]
    by_order, by_excess = {}, {}
    for rec in classes:
        S = rec["support_rows"]
        n = len(S)
        assert all(len(row) == n for row in S)
        edges = [(i, j) for i in range(n) for j in range(n) if S[i][j] == "1"]
        s = len(edges) - 2 * n
        fi, pms = fully_indecomposable(n, edges)
        assert fi, f"class {rec['class_index']}: not fully indecomposable"
        for e in edges:
            rest = [f for f in edges if f != e]
            assert not fully_indecomposable(n, rest)[0], \
                f"class {rec['class_index']}: not nearly decomposable (edge {e} redundant)"
        d = len(edges) - 2 * n + 1
        ours = {"order": n, "edge_count": len(edges), "excess": s,
                "matching_count": len(pms), "face_dimension": d}
        bad = {k: (v, rec[k]) for k, v in ours.items() if k in rec and rec[k] != v}
        assert not bad, f"class {rec['class_index']}: record disagrees with the support: {bad}"
        free, forms, D = parametrize(n, edges)
        assert len(free) == d
        by_order[n] = by_order.get(n, 0) + 1
        by_excess[s] = by_excess.get(s, 0) + 1
        if rec["class_index"] in skip:
            continue
        eidx = {e: k for k, e in enumerate(edges)}
        out.append(f"{rec['class_index']} {n} {len(edges)} {d} {D} {len(pms)}")
        out += [" ".join(map(str, f)) for f in forms]
        out += [" ".join(str(eidx[(r, m[r])]) for r in range(n)) for m in pms]
    open(dst, "w").write("\n".join(out) + "\n")
    print(f"classes checked: {len(classes)} (all fully indecomposable and nearly decomposable;"
          f" every recorded order, edge count, excess, matching count and face dimension agrees)")
    print("by order :", dict(sorted(by_order.items())))
    print("by excess:", dict(sorted(by_excess.items())))


if __name__ == "__main__":
    skipped = ()
    if len(sys.argv) > 4 and sys.argv[3] == "--skip":
        skipped = tuple(int(v) for v in sys.argv[4].split(","))
    main(sys.argv[1], sys.argv[2], skipped)
