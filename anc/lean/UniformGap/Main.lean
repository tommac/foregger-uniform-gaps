import UniformGap.Contraction

/-!
# The uniform gap in Foregger's inequality

**Theorem.**  Let `n ≥ 2` and let `A` be a doubly stochastic `n × n` matrix whose support is
nearly decomposable and is not a cycle support.  Then

  `per A ≥ (32/27) · 2^(1-n)`.

The constant `32/27` is attained in order four.

Lavi's theorem (Foregger's conjecture, `LaviSection2.foregger_conjecture`) gives
`per A ≥ 2^(1-n)` for every nearly decomposable doubly stochastic matrix, with equality
exactly on the cycle supports, at `½(I + P)`.  The theorem above says that off the cycle
supports the bound improves by the factor `32/27`, uniformly in `n`.

* `gapAt_all`: the induction, in the form used inside the proof (whole faces, the constant
  `foreggerTarget n`);
* `uniform_gap`, `uniform_gap_face`: the theorem for a matrix and for a face, in the
  vocabulary of Lavi's Theorem 1.1 (`2^(1-n)` as an integer power; "not a cycle support"
  as "not both connected and 2-regular");
* `uniform_gap_of_not_isCycleSupport`, `uniform_gap_of_hub`, `uniform_gap_of_entries`: the
  same with the hypothesis `¬ IsCycleSupport`, with a line of degree at least three, and
  with more than `2n` nonzero entries;
* `uniform_gap_sharp`: a doubly stochastic `4 × 4` matrix with nearly decomposable
  noncycle support and permanent exactly `(32/27) · 2^(1-4) = 4/27`.

The induction is Lavi's (Section 7 of the preprint), run with a stronger hypothesis.  The
contraction branch is `contraction_gap_column`, `contraction_gap_row`; the terminal branch
is `terminal_interior_gap`.  The equality case, that the extremal matrix is unique up to
permutations of rows and columns, is in `Equality.lean`.
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- **The induction.**  In every order `n`, on the face of every nearly decomposable support
that is not a cycle support, the permanent is at least `(32/27) · foreggerTarget n`.  (For
`n ≥ 1`, `foreggerTarget n = 2^(1-n)`.  Orders `0`, `1`, `2` are vacuous: the supports of
order `0` and `2` are cycle supports, and the face of order one is empty.) -/
theorem gapAt_all : ∀ n, GapAt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D hD hnc A hA
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · interval_cases n
      · exact absurd ⟨1, 1, 1, fun i => i.elim0, fun i => i.elim0⟩ hnc
      · exact absurd hA (not_inFace_of_nearlyDecomposable_one hD A)
      · exact absurd (isCycleSupport_of_nearlyDecomposable_two hD) hnc
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨Y, hY⟩ := exists_faceMinimizer ⟨A, hA⟩
      refine le_trans ?_ (hY.2 A hA)
      by_cases hT : Terminal D
      · exact terminal_interior_gap hge D hD hT hY.1
          (fun i j h => (faceMinimizer_support_eq_of_nearlyDecomposable hD hY i j).2 h)
          (fun k hk => ih k hk)
      · rcases (exists_nd_contraction_iff_not_terminal D).2 hT with
          ⟨r, s, c, hrs, hrc, hsc, hdeg, hND⟩ | ⟨r, c, d, hcd, hrc, hrd, hdeg, hND⟩
        · exact contraction_gap_column (by omega) (ih m (Nat.lt_succ_self m)) hD hnc hY hrs
            hrc hsc hdeg hND
        · exact contraction_gap_row (by omega) (ih m (Nat.lt_succ_self m)) hD hnc hY hcd
            hrc hrd hdeg hND

/-- **The uniform gap theorem, with `¬ IsCycleSupport`.**  For `n ≥ 2`, every doubly
stochastic `n × n` matrix whose support is nearly decomposable and not a cycle support has
`per A ≥ (32/27) · 2^(1-n)`. -/
theorem uniform_gap_of_not_isCycleSupport {n : ℕ} (hn : 2 ≤ n) {A : Square n}
    (hA : DoublyStochastic A) (hND : NearlyDecomposable (support A))
    (hnc : ¬IsCycleSupport (support A)) :
    32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ permanent A := by
  rw [← foreggerTarget_eq_zpow (by omega)]
  exact gapAt_all n _ hND hnc A (inFace_support hA)

/-- **The uniform gap theorem.**  Let `n ≥ 2` and let `A` be a doubly stochastic `n × n`
matrix whose support is nearly decomposable.  If the support is not a cycle support, in the
sense of Lavi's Theorem 1.1 (a connected 2-regular bipartite support), then

  `per A ≥ (32/27) · 2^(1-n)`. -/
theorem uniform_gap {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : DoublyStochastic A)
    (hND : NearlyDecomposable (support A))
    (hnc : ¬((supportGraph (support A)).Connected ∧
      (∀ i, rowDegreeOn (support A) i = 2) ∧ (∀ j, columnDegreeOn (support A) j = 2))) :
    32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ permanent A :=
  uniform_gap_of_not_isCycleSupport hn hA hND
    (fun h => hnc ((isCycleSupport_iff_connected_two_regular hn).1 h))

/-- **The uniform gap theorem on a face.**  If a nearly decomposable support `D` of order
`n ≥ 2` is not a cycle support, then every doubly stochastic matrix supported in `D`,
including those with smaller support, has permanent at least `(32/27) · 2^(1-n)`; that is,
`min_{A ∈ Ω(D)} per A ≥ (32/27) · 2^(1-n)`.  Compare
`LaviSection2.lavi_theorem_1_1_moreover_unconditional`, which gives `> 2^(1-n)`. -/
theorem uniform_gap_face {n : ℕ} (hn : 2 ≤ n) {D : Fin n → Fin n → Prop}
    (hD : NearlyDecomposable D)
    (hnc : ¬((supportGraph D).Connected ∧
      (∀ i, rowDegreeOn D i = 2) ∧ (∀ j, columnDegreeOn D j = 2)))
    {A : Square n} (hA : InFace D A) :
    32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ permanent A := by
  rw [← foreggerTarget_eq_zpow (by omega)]
  exact gapAt_all n D hD (fun h => hnc ((isCycleSupport_iff_connected_two_regular hn).1 h)) A hA

/-- **The uniform gap theorem, with a hub.**  For `n ≥ 2`, a doubly stochastic `n × n`
matrix with nearly decomposable support and a row or a column with at least three nonzero
entries has `per A ≥ (32/27) · 2^(1-n)`. -/
theorem uniform_gap_of_hub {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : DoublyStochastic A)
    (hND : NearlyDecomposable (support A))
    (hhub : (∃ i, 3 ≤ rowDegreeOn (support A) i) ∨ ∃ j, 3 ≤ columnDegreeOn (support A) j) :
    32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ permanent A := by
  refine uniform_gap_of_not_isCycleSupport hn hA hND fun hcyc => ?_
  rcases hhub with ⟨i, hi⟩ | ⟨j, hj⟩
  · have := hcyc.rowDegreeOn_eq_two hn i
    omega
  · have := hcyc.columnDegreeOn_eq_two hn j
    omega

/-- A matrix of order `n` with more than `2n` nonzero entries has a row with at least three
nonzero entries. -/
theorem exists_three_le_rowDegreeOn_of_card {n : ℕ} {A : Square n}
    (hcard : 2 * n < (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card) :
    ∃ i, 3 ≤ rowDegreeOn (support A) i := by
  classical
  by_contra h
  push Not at h
  have hrow : ∀ i, (Finset.univ.filter fun j : Fin n => A i j ≠ 0).card ≤ 2 := by
    intro i
    have hi := h i
    have heq : rowNeighborsOn (support A) {i} =
        Finset.univ.filter fun j : Fin n => A i j ≠ 0 := by
      ext j
      simp [mem_rowNeighborsOn, support]
    unfold rowDegreeOn at hi
    rw [heq] at hi
    omega
  have hsum : (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card =
      ∑ i, (Finset.univ.filter fun j : Fin n => A i j ≠ 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  have hle : ∑ i : Fin n, (Finset.univ.filter fun j : Fin n => A i j ≠ 0).card ≤
      ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => hrow i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

/-- **The uniform gap theorem, with the number of entries.**  For `n ≥ 2`, a doubly
stochastic `n × n` matrix with nearly decomposable support and more than `2n` nonzero
entries has `per A ≥ (32/27) · 2^(1-n)`. -/
theorem uniform_gap_of_entries {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : DoublyStochastic A)
    (hND : NearlyDecomposable (support A))
    (hcard : 2 * n < (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card) :
    32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ permanent A :=
  uniform_gap_of_hub hn hA hND (Or.inl (exists_three_le_rowDegreeOn_of_card hcard))

/-- **The constant `32/27` is attained.**  There is a doubly stochastic `4 × 4` matrix whose
support is nearly decomposable and not a cycle support, with permanent exactly
`(32/27) · 2^(1-4)`, that is, `4/27`.  It is the expanded matrix of the uniform flow on the
core of order one with three occurrences (Lavi's remark after (7.2),
`LaviSection2.lavi_eq_7_2_sharp`); its support is the theta graph `Θ(3,3,3)`. -/
theorem uniform_gap_sharp :
    ∃ A : Square 4, DoublyStochastic A ∧ NearlyDecomposable (support A) ∧
      ¬IsCycleSupport (support A) ∧
      permanent A = 32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - ((4 : ℕ) : ℤ)) := by
  let row : Fin 3 → Unit := fun _ => ()
  let col : Fin 3 → Unit := fun _ => ()
  have hbal : Fintype.card Unit = Fintype.card Unit := rfl
  have hU : Fintype.card Unit = 1 := Fintype.card_unit
  have hE : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hFI : CoreFI row col univ := by
    refine ⟨fun R hR hlt => ?_, fun u => ⟨0, mem_univ _, rfl⟩⟩
    have hpos := hR.card_pos
    rw [hU] at hlt
    omega
  have hL : removableSet row col univ = univ :=
    removableSet_eq_univ_order_one hU (by rw [hE]; norm_num)
  have hcR : Fintype.card (Unit ⊕ ↥(removableSet row col univ)) = 3 + 1 := by
    rw [Fintype.card_sum, Fintype.card_coe, hL, Finset.card_univ, hE, hU]
  let eR : Fin (3 + 1) ≃ Unit ⊕ ↥(removableSet row col univ) :=
    (Fintype.equivFinOfCardEq hcR).symm
  obtain ⟨hmin, hper⟩ :=
    lavi_eq_7_2_sharp (row := row) (col := col) hbal hU (by rw [hE]) eR eR
  have hcol2 : ∀ v, 2 ≤ (colOcc col univ v).card := by
    intro v
    have hall : colOcc col univ v = univ := by
      ext e
      simp [colOcc]
    rw [hall, Finset.card_univ, hE]
    norm_num
  have hND : NearlyDecomposable (expSupport row col (removableSet row col univ) eR eR) :=
    nearlyDecomposable_expSupport_canonical_of_colOcc hbal hFI hcol2 (by norm_num) eR eR
  have hnc : ¬IsCycleSupport (expSupport row col (removableSet row col univ) eR eR) := by
    refine not_isCycleSupport_expSupport hFI (by norm_num) eR eR (Or.inl ⟨(), ?_⟩)
    have hall : rowSet row () = univ := by
      ext e
      simp [rowSet]
    rw [hall, Finset.card_univ, hE]
  have hsupp := faceMinimizer_support_eq hND hmin
  refine ⟨_, hmin.1.1, hsupp ▸ hND, hsupp ▸ hnc, ?_⟩
  rw [hper, hE]
  norm_num

end UniformGap
