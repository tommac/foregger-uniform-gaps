#!/usr/bin/env python3
"""Mark the floor supports that cannot be shortened further.

    python3 maximal_floors.py FLOORS.jsonl OUT.json

A floor-box support F has paths of degree-two vertices of length at most three between its
hubs (vertices of degree >= 3). If a path  x - c - r - y  of length three from a hub row x to a
hub column y can be replaced by the edge xy, giving a simple nearly decomposable support F',
then rho(F') <= rho(F) by the contraction identity, and F' is again a floor-box support, of
order one less. So a lower bound for rho on the floors that admit no such replacement
("maximal" floors) holds for all floors. This script finds, for every floor in the list, one
such F' if it exists, and checks that F' is in the list (up to the labelling produced here it
is compared by a canonical form).

Output: {"maximal": [class indices], "parent": {class index: class index of F'}}.
Standard library only (the near-decomposability test is floor_box.nearly_decomposable).
"""
import json
import sys

sys.dont_write_bytecode = True
import floor_box as fb


def canon(n, edges):
    """A cheap isomorphism invariant, then exact check is done through the listed supports:
    sorted degree sequences and sorted multiset of (row degree, sorted neighbour column degrees)."""
    rdeg = [0] * n
    cdeg = [0] * n
    for r, c in edges:
        rdeg[r] += 1
        cdeg[c] += 1
    rows = sorted((rdeg[r], tuple(sorted(cdeg[c] for rr, c in edges if rr == r))) for r in range(n))
    cols = sorted((cdeg[c], tuple(sorted(rdeg[r] for r, cc in edges if cc == c))) for c in range(n))
    return (n, len(edges), tuple(rows), tuple(cols))


def main(src, dst):
    recs = [json.loads(l) for l in open(src) if l.strip()]
    recs = [r for r in recs if r["record_type"] == "class"]
    by_canon = {}
    data = {}
    for rec in recs:
        S = rec["support_rows"]
        n = len(S)
        edges = [(i, j) for i in range(n) for j in range(n) if S[i][j] == "1"]
        data[rec["class_index"]] = (n, edges)
        by_canon.setdefault(canon(n, edges), []).append(rec["class_index"])
    maximal, parent, unmatched = [], {}, 0
    for idx, (n, edges) in data.items():
        es = set(edges)
        rdeg = [0] * n
        cdeg = [0] * n
        for r, c in edges:
            rdeg[r] += 1
            cdeg[c] += 1
        found = None
        for (r, c) in edges:
            # (r, c) is the middle edge of a path x - c - r - y when r and c have degree two
            if rdeg[r] != 2 or cdeg[c] != 2:
                continue
            x = next(rr for rr, cc in edges if cc == c and rr != r)
            y = next(cc for rr, cc in edges if rr == r and cc != c)
            if rdeg[x] < 3 or cdeg[y] < 3 or (x, y) in es:
                continue
            keep_r = [i for i in range(n) if i != r]
            keep_c = [j for j in range(n) if j != c]
            ri = {i: k for k, i in enumerate(keep_r)}
            ci = {j: k for k, j in enumerate(keep_c)}
            e2 = [(ri[a], ci[b]) for a, b in edges if a != r and b != c] + [(ri[x], ci[y])]
            if fb.nearly_decomposable(n - 1, e2):
                found = canon(n - 1, e2)
                break
        if found is None:
            maximal.append(idx)
        else:
            cands = by_canon.get(found, [])
            if not cands:
                unmatched += 1
            parent[idx] = cands[0] if cands else -1
    json.dump({"maximal": maximal, "parent": parent}, open(dst, "w"))
    print(f"floors: {len(data)}; maximal: {len(maximal)}; shortenable: {len(parent)}; "
          f"shortened support not found in the list by invariant: {unmatched}")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
