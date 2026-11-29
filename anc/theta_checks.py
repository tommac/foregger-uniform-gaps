#!/usr/bin/env python3
"""Exact facts about theta graphs used in the paper.

    python3 theta_checks.py [OUT.jsonl]

1. The permanent formula on a theta face, checked against a direct sum over
   permutations at random rational points.
2. per T = 4/27 for the 4 x 4 matrix T of Theorem 1, and the value 20/243 at the point
   t = (1/3, 1/3, 1/3) of Theta(3,3,5). That matrix contracts to T and is not a minimizer
   (20/243 > theta_5 / 16), as Lemma 8 predicts.
3. The exact upper bounds of Lemma 10(1):
     rho(Theta(3,3,5)) <= value at t = (3017, 3017, 3966)/10000 <= 1.22725,
     rho(Theta(3,3,7)) <= value at t = (2875, 2875, 4250)/10000 <= 1.24655 < 8192/6561.
4. With OUT.jsonl: writes the supports Theta(3,3,7), Theta(3,5,5), Theta(3,3,9) (and
   Theta(3,3,5)) as 0/1 matrices, for prepare_faces.py and certify_faces.c, which prove the
   lower bounds of Lemma 10.

Standard library only; exact rational arithmetic.
"""
import itertools
import json
import random
import sys
from fractions import Fraction as Fr


def theta_matrix(a, t):
    """Doubly stochastic matrix on Theta(2a1+1, 2a2+1, 2a3+1) at the point t.
    Row 0 and column 0 are the hubs; path i has a_i private columns and a_i private rows and
    carries t_i, 1 - t_i, ..., t_i."""
    n = 1 + sum(a)
    A = [[Fr(0)] * n for _ in range(n)]
    nxt = 1
    for a_i, t_i in zip(a, t):
        cols = list(range(nxt, nxt + a_i))
        rows = list(range(nxt, nxt + a_i))
        nxt += a_i
        prev = 0                      # hub row
        for c, r in zip(cols, rows):
            A[prev][c] = t_i           # prev row -- private column : t
            A[r][c] = 1 - t_i          # private row -- private column : 1 - t
            prev = r
        A[prev][0] = t_i               # last row -- hub column : t
    return A


def per_brute(A):
    n = len(A)
    tot = Fr(0)
    for p in itertools.permutations(range(n)):
        w = Fr(1)
        for i in range(n):
            w *= A[i][p[i]]
            if not w:
                break
        tot += w
    return tot


def per_formula(a, t):
    tot = Fr(0)
    for i in range(3):
        w = t[i] ** (a[i] + 1)
        for j in range(3):
            if j != i:
                w *= (1 - t[j]) ** a[j]
        tot += w
    return tot


def rho(a, t):
    return 2 ** sum(a) * per_formula(a, t)      # 2^(n-1), n = 1 + sum(a)


def main():
    random.seed(1)
    # 1. formula against brute force
    for a in [(1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 1, 3)]:
        for _ in range(3):
            x, y = Fr(random.randint(1, 40), 100), Fr(random.randint(1, 40), 100)
            t = (x, y, 1 - x - y)
            A = theta_matrix(a, t)
            n = len(A)
            assert all(sum(r) == 1 for r in A) and all(sum(A[i][j] for i in range(n)) == 1 for j in range(n))
            assert per_brute(A) == per_formula(a, t), (a, t)
    print("permanent formula on theta faces: agrees with the sum over permutations")

    # 2. the matrix T and the equality-case value
    third = Fr(1, 3)
    T = theta_matrix((1, 1, 1), (third, third, third))
    assert per_brute(T) == Fr(4, 27) and 8 * Fr(4, 27) == Fr(32, 27)
    print("per T = 4/27, so 2^3 per T = 32/27; entries of T:", sorted({str(v) for r in T for v in r}))
    v = per_formula((1, 1, 2), (third, third, third))
    assert v == Fr(20, 243) and Fr(32, 27) / 16 == Fr(18, 243)
    print("Theta(3,3,5) at t = (1/3,1/3,1/3): per = 20/243, not 18/243 = (32/27) 2^-4")

    # 3. upper bounds
    c = Fr(8192, 6561)
    u5 = rho((1, 1, 2), (Fr(3017, 10000), Fr(3017, 10000), Fr(3966, 10000)))
    u6 = rho((1, 1, 3), (Fr(2875, 10000), Fr(2875, 10000), Fr(4250, 10000)))
    assert Fr(32, 27) < u5 <= Fr(122725, 100000) < Fr(124, 100) < u6 <= Fr(124655, 100000) < c
    print(f"theta_5 <= {float(u5):.10f} <= 1.22725")
    print(f"theta_6 <= {float(u6):.10f} <= 1.24655 < 8192/6561 = {float(c):.10f}")

    # 4. supports for the certified lower bounds
    if len(sys.argv) > 1:
        fams = [(1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 1, 4)]
        with open(sys.argv[1], "w") as f:
            f.write(json.dumps({"record_type": "header", "exact_isomorphism_class_count": len(fams)}) + "\n")
            for k, a in enumerate(fams):
                A = theta_matrix(a, (Fr(1, 4), Fr(1, 4), Fr(1, 2)))
                rows = ["".join("1" if v else "0" for v in r) for r in A]
                n = len(rows)
                f.write(json.dumps({"record_type": "class", "class_index": k, "order": n,
                                    "excess": 1, "edge_count": sum(r.count("1") for r in rows),
                                    "theta": [2 * x + 1 for x in a], "support_rows": rows}) + "\n")
        print("wrote", sys.argv[1], "with Theta(3,3,5), Theta(3,3,7), Theta(3,5,5), Theta(3,3,9)")


if __name__ == "__main__":
    main()
