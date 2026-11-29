# Ancillary files

Computations and formal proofs for the paper.

- `lean/` is the Lean 4 formalization of the two gap theorems (Theorem 1 with its equality
  case; the inequality and the sharpness of Theorem 2), on top of the Lean formalization of
  Lavi's proof. See `lean/README.md`.
- The proof of Theorem 3 uses `theta_checks.py` and the four certified bounds of Lemma 10.
- The rest is the independent confirmation of the three theorems for n ≤ 13 (Section 7).

| File | What it does |
|---|---|
| `theta_checks.py` | Exact rational arithmetic: the permanent formula on theta faces (checked against the sum over permutations), per T = 4/27, the value 20/243 at the point of Θ(3,3,5) that contracts to T, and the upper bounds on θ₅ and θ₆. |
| `run_theta_checks.sh` | Runs `theta_checks.py`, then proves the four lower bounds of Lemma 10 with `prepare_faces.py` and `certify_faces.c`. Output: `theta_checks-output.txt`. A few seconds. |
| `prepare_faces.py` | From each 0/1 support: checks full indecomposability and near decomposability by brute force, and writes an integer parametrization of the face of doubly stochastic matrices. Python standard library only. |
| `certify_faces.c` | Branch-and-bound proof that 2^(n−1)·per ≥ P/Q on every face of a file (`./certify_faces faces.txt P Q`). The comment at its top gives the rounding argument. |
| (not in this folder) | The list of the 13,268 nearly decomposable floor supports of order ≤ 13 is the file `data/floorbox_order13.jsonl.gz` of the companion paper: https://github.com/tommac/foregger-order-13 (doi:10.5281/zenodo.24651206). |
| `floor_box.py`, `foregger_dense.py` | How that list was produced (about 9 hours); `foregger_dense.py` enumerates the cores. |
| `maximal_floors.py` | Marks the floors that cannot be shortened further (not needed for the results; it shows which floors carry the bound for the others). |
| `gap-n13-output.txt` | Output of the n ≤ 13 runs at the targets 32/27 and 8192/6561. |
| `gap2-n13-output.txt` | Output of the n ≤ 13 runs for Theorem 2, at the targets 129/100 and 12928/10000 (γ = 1.292836…): all 13,267 floor supports with at least 2n+2 positions, 0 failures; 2,927,532,239 and 3,888,036,449 boxes. |

Reproduce the n ≤ 13 confirmation (several CPU-hours; the faces can be split over cores):

```bash
gunzip -c floorbox_order13.jsonl.gz > floorbox_order13.jsonl                 # the list, from the companion paper
python3 prepare_faces.py floorbox_order13.jsonl faces.txt --skip 0   # class 0 is Theta(3,3,3), where the minimum is 32/27
cc -O2 -o certify_faces certify_faces.c
./certify_faces faces.txt 8192 6561
./certify_faces faces.txt 12928 10000  # Theorem 2, up to the constant (about 1.7 CPU-hours)
```
