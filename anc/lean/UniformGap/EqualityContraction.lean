import UniformGap.EqualityTerminal

/-!
# No equality after a contraction

Let `A` minimize the permanent on a face, let `c` be a column whose positive entries are in
the rows `r ≠ s`, and let `C(A)` be the contraction.  Foregger's identity gives
`per C(A) = 2 per A`.  If the contraction `C(A)` is itself a permanent minimizer on some
face, then

  `A r c = A s c = 1/2`

(`contract_half`).  Indeed `per A(s|c)` is the permanent of `C(A)` with the merged row
replaced by row `r` of `A`; expanding along that row and using the cofactor identity for
`C(A)` gives `per A(s|c) = (1 - A r c) per C(A)`, while `per A(s|c) = per A` by the
cofactor identity for `A`.

Consequently equality in the gap theorem cannot occur in the contraction branch
(`no_equality_contraction_column`, `no_equality_contraction_row`): `C(A)` would be an
equality case of smaller order, hence a minimizer with all entries in `{0, 1/3, 2/3}`, and
the entries of row `r` off column `c`, which are entries of `C(A)`, would sum to `1/2`.
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- **The contracted column of a minimizer whose contraction is a minimizer.**  Let `A`
minimize the permanent on a face, with the positive entries of column `c` exactly in the rows
`r ≠ s`.  If the contraction `C(A)` minimizes the permanent on some face, then
`A r c = A s c = 1/2`. -/
theorem contract_half {m : ℕ} {D : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Prop}
    {A : Square (m + 1 + 1)} (hA : FaceMinimizer D A) {r s c : Fin (m + 1 + 1)}
    (hrs : r ≠ s) (hr : A r c ≠ 0) (hs : A s c ≠ 0) (hc : ∀ i, i ≠ r → i ≠ s → A i c = 0)
    {D' : Fin (m + 1) → Fin (m + 1) → Prop}
    (hB : FaceMinimizer D' (contractMatrix A r s c)) :
    A r c = 1 / 2 ∧ A s c = 1 / 2 := by
  obtain ⟨-, hper, -⟩ := faceMinimizer_contraction hA hrs hr hs hc
  have hcs := faceMinimizer_cofactor_eq hA hs
  have hpos : 0 < permanent A := permanent_pos_of_doublyStochastic hA.1.1
  obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hrs
  -- `A(s|c)` is `C(A)` with the merged row replaced by row `r` of `A`
  have h1 : (contractMatrix A r s c).updateRow i0 (fun j => A r (c.succAbove j)) =
      A.submatrix s.succAbove c.succAbove := by
    ext i j
    by_cases hi : i = i0
    · subst hi
      simp [hi0]
    · have hne : s.succAbove i ≠ r := by
        rw [← hi0]
        exact fun h => hi (Fin.succAbove_right_injective h)
      simp [Matrix.updateRow_ne hi, contractMatrix, hne]
  have hcof : cofactor A s c =
      ∑ j, A r (c.succAbove j) * cofactor (contractMatrix A r s c) i0 j := by
    rw [cofactor, ← h1, permanent_row_expansion _ i0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.updateRow_self]
    congr 1
    unfold cofactor
    congr 1
    ext a b
    simp [Matrix.submatrix_apply]
  have hterm : ∀ j, A r (c.succAbove j) * cofactor (contractMatrix A r s c) i0 j =
      A r (c.succAbove j) * permanent (contractMatrix A r s c) := by
    intro j
    by_cases h0 : A r (c.succAbove j) = 0
    · rw [h0, zero_mul, zero_mul]
    · have hB0 : contractMatrix A r s c i0 j ≠ 0 := by
        rw [contractMatrix_merged A c hi0 j]
        have h1' := hA.1.1.1 r (c.succAbove j)
        have h2' := hA.1.1.1 s (c.succAbove j)
        intro hsum
        exact h0 (by linarith)
      rw [faceMinimizer_cofactor_eq hB hB0]
  have hrowsum : ∑ j, A r (c.succAbove j) = 1 - A r c := by
    have h := hA.1.1.2.1 r
    rw [Fin.sum_univ_succAbove _ c] at h
    linarith
  have hval : cofactor A s c = (1 - A r c) * permanent (contractMatrix A r s c) := by
    rw [hcof, Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, hrowsum]
  rw [hcs, hper] at hval
  have hr2 : A r c = 1 / 2 := by
    have h : permanent A * ((1 - A r c) * 2) = permanent A * 1 := by linarith
    have h' := mul_left_cancel₀ hpos.ne' h
    linarith
  have hcsum : A r c + A s c = 1 := by
    rw [← Fintype.sum_eq_add r s hrs (fun x hx => hc x hx.1 hx.2)]
    exact hA.1.1.2.2 c
  exact ⟨hr2, by linarith⟩

/-- Row form of `contract_half`, by transposition: if the positive entries of row `r` of a
minimizer `A` are exactly in the columns `c ≠ d`, and the contraction at that row (the column
contraction of the transpose) minimizes the permanent on some face, then
`A r c = A r d = 1/2`. -/
theorem contract_half_row {m : ℕ} {D : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Prop}
    {A : Square (m + 1 + 1)} (hA : FaceMinimizer D A) {r c d : Fin (m + 1 + 1)}
    (hcd : c ≠ d) (hc : A r c ≠ 0) (hd : A r d ≠ 0) (hr : ∀ j, j ≠ c → j ≠ d → A r j = 0)
    {D' : Fin (m + 1) → Fin (m + 1) → Prop}
    (hB : FaceMinimizer D' (contractMatrix A.transpose c d r)) :
    A r c = 1 / 2 ∧ A r d = 1 / 2 :=
  contract_half (faceMinimizer_transpose hA) hcd hc hd hr hB

/-- A finite sum of numbers in `{0, 1/3, 2/3}` is a natural number of thirds. -/
theorem sum_thirds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i = 0 ∨ f i = 1 / 3 ∨ f i = 2 / 3) :
    ∃ k : ℕ, ∑ i ∈ s, f i = (k : ℝ) / 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨k, hk⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, hk]
    rcases h a (Finset.mem_insert_self a s) with h0 | h1 | h2
    · exact ⟨k, by rw [h0]; ring⟩
    · exact ⟨k + 1, by rw [h1]; push_cast; ring⟩
    · exact ⟨k + 2, by rw [h2]; push_cast; ring⟩

/-- A natural number of thirds is not one half. -/
theorem thirds_ne_half (k : ℕ) : (k : ℝ) / 3 ≠ 1 / 2 := by
  intro h
  have h2 : (2 : ℝ) * k = 3 := by linarith
  have h3 : 2 * k = 3 := by exact_mod_cast h2
  omega

/-- **No equality in the contraction branch, column form.**  Assume that in order `m ≥ 2`
every equality case of the gap theorem has all entries in `{0, 1/3, 2/3}`.  Then a permanent
minimizer `A` on the face of a nearly decomposable noncycle support `D` of order `m + 1`
with `per A = (32/27) · 2^(-m)` cannot have a degree-two column with a nearly decomposable
contraction. -/
theorem no_equality_contraction_column {m : ℕ} (hm : 2 ≤ m)
    (hIH : ∀ B : Square m, DoublyStochastic B → NearlyDecomposable (support B) →
      ¬IsCycleSupport (support B) → permanent B = 32 / 27 * foreggerTarget m →
      ∀ i j, B i j = 0 ∨ B i j = 1 / 3 ∨ B i j = 2 / 3)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    (hnc : ¬IsCycleSupport D) {A : Square (m + 1)} (hA : FaceMinimizer D A)
    (heq : permanent A = 32 / 27 * foreggerTarget (m + 1))
    {r s c : Fin (m + 1)} (hrs : r ≠ s) (hrc : D r c) (hsc : D s c)
    (hdeg : columnDegreeOn D c = 2)
    (hND : NearlyDecomposableOn (contractColumn D r s c)) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hDS, hNDc, hper⟩ := faceMinimizer_contraction_nd hD hA hrs hrc hsc hdeg hND
  have hncB := not_isCycleSupport_contractMatrix hm hD hnc hA hrs hrc hsc hdeg
  have hBeq : permanent (contractMatrix A r s c) = 32 / 27 * foreggerTarget (k + 1) := by
    rw [hper, heq, ← two_mul_foreggerTarget_succ (by omega : 1 ≤ k + 1)]
    ring
  have hthirds := hIH _ hDS hNDc hncB hBeq
  have hBmin : FaceMinimizer (support (contractMatrix A r s c)) (contractMatrix A r s c) := by
    refine ⟨inFace_support hDS, fun X hX => ?_⟩
    rw [hBeq]
    exact gapAt_all _ _ hNDc hncB X hX
  obtain ⟨hr, hs, hc⟩ := faceMinimizer_column_entries hD hA hrs hrc hsc hdeg
  obtain ⟨hr2, -⟩ := contract_half hA hrs hr hs hc hBmin
  have hrowsum : ∑ j, A r (c.succAbove j) = 1 / 2 := by
    have h := hA.1.1.2.1 r
    rw [Fin.sum_univ_succAbove _ c] at h
    linarith
  obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hrs
  have hterms : ∀ j ∈ (univ : Finset (Fin (k + 1))), A r (c.succAbove j) = 0 ∨
      A r (c.succAbove j) = 1 / 3 ∨ A r (c.succAbove j) = 2 / 3 := by
    intro j _
    by_cases h0 : A r (c.succAbove j) = 0
    · exact Or.inl h0
    · have hs0 : A s (c.succAbove j) = 0 := by
        by_contra h1
        exact Fin.succAbove_ne c j (nearlyDecomposable_common_neighbor_unique (by omega) hD
          hrs hrc hsc (hA.1.2 _ _ h0) (hA.1.2 _ _ h1))
      have h := hthirds i0 j
      rwa [contractMatrix_merged A c hi0, hs0, add_zero] at h
  obtain ⟨q, hq⟩ := sum_thirds _ _ hterms
  rw [hrowsum] at hq
  exact thirds_ne_half q hq.symm

/-- **No equality in the contraction branch, row form**, by transposition. -/
theorem no_equality_contraction_row {m : ℕ} (hm : 2 ≤ m)
    (hIH : ∀ B : Square m, DoublyStochastic B → NearlyDecomposable (support B) →
      ¬IsCycleSupport (support B) → permanent B = 32 / 27 * foreggerTarget m →
      ∀ i j, B i j = 0 ∨ B i j = 1 / 3 ∨ B i j = 2 / 3)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    (hnc : ¬IsCycleSupport D) {A : Square (m + 1)} (hA : FaceMinimizer D A)
    (heq : permanent A = 32 / 27 * foreggerTarget (m + 1))
    {r c d : Fin (m + 1)} (hcd : c ≠ d) (hrc : D r c) (hrd : D r d)
    (hdeg : rowDegreeOn D r = 2)
    (hND : NearlyDecomposableOn (contractRow D r c d)) : False :=
  no_equality_contraction_column hm hIH (nearlyDecomposable_transposeSupport hD)
    (fun hc => hnc (isCycleSupport_of_transposeSupport (by omega) hD.1 hc))
    (faceMinimizer_transpose hA) (by rw [permanent_transpose]; exact heq) hcd
    (show transposeSupport D c r from hrc) (show transposeSupport D d r from hrd) hdeg
    ((nearlyDecomposableOn_contractRow_iff D r c d).1 hND)

end UniformGap
