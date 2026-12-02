# Lean 4 formalization of the two gap theorems

Machine-checked proofs of Theorem 1 (with its equality case) and of Theorem 2 (the
inequality and its sharpness) of the paper, on top of the Lean formalization of Lavi's
proof of Foregger's conjecture
([tommac/lavi-section2-lean](https://github.com/tommac/lavi-section2-lean), v1.3.1,
doi:10.5281/zenodo.24254583).

## What is proved

For a doubly stochastic matrix `A` of order `n ≥ 2` whose support is nearly decomposable
(`UniformGap/Main.lean`, `Equality.lean`, `SecondGap.lean`, `SecondGapSharp.lean`):

```lean
theorem uniform_gap_of_entries {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : DoublyStochastic A)
    (hND : NearlyDecomposable (support A))
    (hcard : 2 * n < (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card) :
    32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ permanent A

theorem uniform_gap_eq_iff_of_entries {n : ℕ} (hn : 2 ≤ n) {A : Square n}
    (hA : DoublyStochastic A) (hND : NearlyDecomposable (support A))
    (hcard : 2 * n < (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card) :
    permanent A = 32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ↔
      ∃ σ τ : Fin n ≃ Fin 4, ∀ i j, A i j = thetaT (σ i) (τ j)

theorem second_gap {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : DoublyStochastic A)
    (hND : NearlyDecomposable (support A))
    (hcard : 2 * n + 2 ≤ (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card) :
    gammaC * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ permanent A

theorem second_gap_sharp :
    ∃ A : Square 6, DoublyStochastic A ∧ NearlyDecomposable (support A) ∧
      2 * 6 + 2 ≤ (Finset.univ.filter fun p : Fin 6 × Fin 6 => A p.1 p.2 ≠ 0).card ∧
      permanent A = gammaC * (2 : ℝ) ^ ((1 : ℤ) - ((6 : ℕ) : ℤ))
```

`Square n`, `permanent`, `DoublyStochastic`, `support`, `NearlyDecomposable` are the
definitions of the formalization of Lavi's proof.

- `thetaT` is the 4 × 4 matrix `T` of the paper (`thetaT_eq` displays it), with rows
  `(1/3, 1/3, 1/3, 0)`, `(2/3, 0, 0, 1/3)`, `(0, 2/3, 0, 1/3)`, `(0, 0, 2/3, 1/3)`.
- `gammaC` is `γ = 2 (1 − t₀) (2 − t₀)⁴`, where `t0` is the root of `2t³ − 5t² + 8t − 4`
  between 0.741944 and 0.741945. `gammaC_cubic`: `γ` is a root of
  `16z³ − 317z² + 13056z − 16384`; `gammaC_gt`, `gammaC_lt`: `1.29282 < γ < 1.29284`.

Other forms of the statements:

- `uniform_gap`, `uniform_gap_eq_iff`: the first gap and its equality case with the
  hypothesis "not a cycle support", in the form used in Lavi's Theorem 1.1 (not both
  connected and 2-regular); `uniform_gap_of_not_isCycleSupport`, `uniform_gap_of_hub`;
- `uniform_gap_face`, `second_gap_face`: the bounds on the whole face Ω(D), including the
  matrices with smaller support;
- `uniform_gap_unique`: the "only if" half of the equality case;
- `uniform_gap_thetaT`: `T` is doubly stochastic, its support is nearly decomposable and not
  a cycle support, and `per T = (32/27)·2^(1−4)`; `permanent_thetaT`: `per T = 4/27`.

Not formalized: the equality case of Theorem 2 (that the extremal matrix is the matrix `S`
of the paper and is unique up to permutations), and Theorem 3, which rests on certified
floating-point computations.

## Files

| File | Contents | Paper |
|---|---|---|
| `Charges.lean` | `three_charges`; cores of order one and two with the constant 32/27; a face bound with a constant gives a bound for the gap | (L5), (L6) |
| `Terminal.lean` | the remainder of a tight cut is not a cycle support; the terminal branch with the constant 32/27 | Branches 2–5, i = 1 |
| `Contraction.lean` | a contraction of a non-cycle support is not a cycle support; the contraction branch | Branch 1, i = 1 |
| `Main.lean` | the induction and the first gap | Theorem 1, inequality |
| `EqualityTerminal.lean` | when the gap of a terminal core equals log(32/27) | Section 5, terminal case |
| `EqualityContraction.lean` | `contract_half`; no equality after a contraction | Lemma 8; Section 5 |
| `Equality.lean` | the matrix `T`; the equality case of the first gap | Theorem 1, equality |
| `Gamma.lean` | `t0`, `gammaC`, the cubic, the enclosure, `five_charges` | the definition of γ, Lemma 5 |
| `SecondGapCores.lean` | cores of order two (sharp); cores without tight cuts with the star | Lemmas 5, 6 |
| `Positions.lean` | counting positions: contractions, two hubs, the core of order one | (L3), bounds on the number of positions of D_can(H), Lemma 7 |
| `SecondGap.lean` | the induction and the second gap | Theorem 2, inequality |
| `SecondGapSharp.lean` | the bound γ is attained in order six | Theorem 2, sharpness |

About 2,950 lines in all. The formal proofs follow the paper, with these differences:

- the proof of the first gap was written first and treats cores of order two by a weaker
  estimate (`three_charges`, `gap_ge_order_two`) than Lemma 5, with log(32/27) in place of
  log γ, and shows that the remainder is not a cycle support instead of counting its
  positions;
- in the contraction branch it compares line degrees (first gap) or counts positions by
  rows (second gap);
- the number of positions of D_can(H) is used through inequalities only
  (`four_le_card_of_positions_order_one`, `positions_expSupport_ge_of_hubs`), not as the
  identity of the paper;
- the equality statement of Lemma 5 is not formalized;
- the properties of `T` and the sharpness of γ come from Lavi's Lemma 3.1 and the
  inequalities themselves, not from listing perfect matchings;
- `contract_half` is stated for any face, with `contract_half_row` for rows.

The quantity ρ(D) of the paper is not defined; `uniform_gap_face` and `second_gap_face`
state the bounds for every matrix of the face Ω(D).

## Build and checks

```bash
lake exe cache get      # Mathlib build archives
lake build
lake env lean AxiomAudit.lean > axioms.txt
python3 scripts/check_axioms.py AxiomAudit.lean axioms.txt
scripts/kernel_check.sh
```

- No `sorry`, `admit`, `native_decide`, added axiom or `set_option` occurs in the sources.
- `AxiomAudit.lean` prints the axioms of 72 theorems; each report is
  `[propext, Classical.choice, Quot.sound]`, the three standard axioms of Lean.
- `scripts/kernel_check.sh` exports the final theorems with all their dependencies and
  re-checks them with `nanoda`, an independent type checker, allowing only those three
  axioms.
- `AxiomAudit-output.txt` and `kernel_check-output.txt` are the outputs of these two checks
  for the files as they stand (2026-11-28): 72 reports, and 55,443 declarations checked with
  no errors.

Toolchain: Lean 4.35.0 and the Mathlib release of the same number, as fixed by
`lean-toolchain` and `lake-manifest.json`.
