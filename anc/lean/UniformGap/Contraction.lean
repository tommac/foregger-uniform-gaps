import UniformGap.Terminal

/-!
# The contraction branch with the constant `32/27`

Branch 1 of Lavi's induction: at a permanent minimizer `A` of the face of a nearly
decomposable support `D` of order `m + 1 ≥ 3`, a degree-two line with a nearly decomposable
contraction gives `per C(A) = 2 per A`, and `C(A)` has nearly decomposable support of order
`m`.  To pass the bound `per ≥ (32/27) · 2^(1-m)` from `C(A)` to `A` one must know that the
support of `C(A)` is not a cycle support.

This is `isCycleSupport_of_contractColumn`: if all lines of the contracted support have
degree at most two, then all lines of `D` have degree at most two, so `D` is a cycle
support.  The two merged rows `r`, `s` share only the contracted column (Lavi's Lemma 2.3),
so the merged row has `deg r + deg s - 2` neighbours; every other line keeps its
neighbours.

`contraction_gap_column`, `contraction_gap_row` are the resulting bounds.
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- The gap bound at order `n`: on the face of every nearly decomposable support of order
`n` that is not a cycle support, the permanent is at least `(32/27) · 2^(1-n)`. -/
def GapAt (n : ℕ) : Prop :=
  ∀ D : Fin n → Fin n → Prop, NearlyDecomposable D → ¬IsCycleSupport D →
    ∀ A : Square n, InFace D A → 32 / 27 * foreggerTarget n ≤ permanent A

/-- **Un-contraction of a cycle support.**  Let `D` be a nearly decomposable support of
order `m + 1 ≥ 3` and `c` a degree-two column of `D` meeting the rows `r ≠ s`.  If every
line of the contracted support has degree at most two, then `D` is a cycle support. -/
theorem isCycleSupport_of_contractColumn {m : ℕ} (hm : 2 ≤ m)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    {r s c : Fin (m + 1)} (hrs : r ≠ s) (hrc : D r c) (hsc : D s c)
    (hdeg : columnDegreeOn D c = 2)
    (hrow : ∀ i, rowDegreeOn (contractColumn D r s c) i ≤ 2)
    (hcol : ∀ j, columnDegreeOn (contractColumn D r s c) j ≤ 2) :
    IsCycleSupport D := by
  classical
  have hpair := column_neighbors_eq_pair_of_degree_two D hrs hrc hsc hdeg
  have hcommon : ∀ j, D r j → D s j → j = c := fun j h1 h2 =>
    nearlyDecomposable_common_neighbor_unique (by omega) hD hrs hrc hsc h1 h2
  -- the two merged rows have degree two
  have hmerged : rowDegreeOn D r ≤ 2 ∧ rowDegreeOn D s ≤ 2 := by
    have hr2 := two_le_rowDegreeOn (by omega) hD.1 r
    have hs2 := two_le_rowDegreeOn (by omega) hD.1 s
    have h := hrow ⟨r, hrs⟩
    unfold rowDegreeOn at h hr2 hs2 ⊢
    have himg : (rowNeighborsOn (contractColumn D r s c) {(⟨r, hrs⟩ : Drop s)}).image
        Subtype.val = (rowNeighborsOn D {r} ∪ rowNeighborsOn D {s}).erase c := by
      ext j
      simp only [Finset.mem_image, mem_rowNeighborsOn, Finset.mem_singleton, exists_eq_left,
        Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨j', hj', rfl⟩
        exact ⟨j'.2, (contractColumn_merged D hrs c j').1 hj'⟩
      · rintro ⟨hjc, hj⟩
        exact ⟨⟨j, hjc⟩, (contractColumn_merged D hrs c ⟨j, hjc⟩).2 hj, rfl⟩
    have hcard : ((rowNeighborsOn D {r} ∪ rowNeighborsOn D {s}).erase c).card ≤ 2 := by
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      exact h
    have hcA : c ∈ rowNeighborsOn D {r} :=
      mem_rowNeighborsOn.2 ⟨r, Finset.mem_singleton_self _, hrc⟩
    have hsub : rowNeighborsOn D {r} ∩ rowNeighborsOn D {s} ⊆ {c} := by
      intro j hj
      rw [Finset.mem_inter, mem_rowNeighborsOn, mem_rowNeighborsOn] at hj
      obtain ⟨⟨i, hi, h1⟩, ⟨i', hi', h2⟩⟩ := hj
      rw [Finset.mem_singleton] at hi hi'
      rw [hi] at h1
      rw [hi'] at h2
      exact Finset.mem_singleton.2 (hcommon j h1 h2)
    have hinter : (rowNeighborsOn D {r} ∩ rowNeighborsOn D {s}).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c)
    have hunion := Finset.card_union_add_card_inter (rowNeighborsOn D {r}) (rowNeighborsOn D {s})
    have herase := Finset.card_erase_of_mem
      (Finset.mem_union_left (rowNeighborsOn D {s}) hcA)
    omega
  -- the other rows keep their neighbours
  have hrowD : ∀ i, rowDegreeOn D i ≤ 2 := by
    intro i
    by_cases hir : i = r
    · rw [hir]
      exact hmerged.1
    by_cases his : i = s
    · rw [his]
      exact hmerged.2
    have h := hrow ⟨i, his⟩
    unfold rowDegreeOn at h ⊢
    have himg : (rowNeighborsOn (contractColumn D r s c) {(⟨i, his⟩ : Drop s)}).image
        Subtype.val = rowNeighborsOn D {i} := by
      ext j
      simp only [Finset.mem_image, mem_rowNeighborsOn, Finset.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨j', hj', rfl⟩
        exact (contractColumn_unmerged D his hir c j').1 hj'
      · intro hj
        have hjc : j ≠ c := by
          intro hjc
          rw [hjc] at hj
          rcases (hpair i).1 hj with h' | h'
          · exact hir h'
          · exact his h'
        exact ⟨⟨j, hjc⟩, (contractColumn_unmerged D his hir c ⟨j, hjc⟩).2 hj, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    exact h
  -- a column other than `c` keeps its neighbours, with `s` replaced by `r`
  have hcolD : ∀ j, columnDegreeOn D j ≤ 2 := by
    intro j
    by_cases hjc : j = c
    · rw [hjc, hdeg]
    have h := hcol ⟨j, hjc⟩
    unfold columnDegreeOn at h ⊢
    refine le_trans (Finset.card_le_card_of_injOn
      (fun i => if hi : i = s then (⟨r, hrs⟩ : Drop s) else ⟨i, hi⟩) ?_ ?_) h
    · intro i hi
      rw [Finset.mem_coe, mem_rowNeighborsOn] at hi ⊢
      obtain ⟨j', hj', hDij⟩ := hi
      rw [Finset.mem_singleton] at hj'
      rw [hj'] at hDij
      refine ⟨⟨j, hjc⟩, Finset.mem_singleton_self _, ?_⟩
      beta_reduce
      by_cases his : i = s
      · rw [dite_eq_left his]
        exact (contractColumn_merged D hrs c ⟨j, hjc⟩).2 (Or.inr (his ▸ hDij))
      · rw [dite_eq_right his]
        by_cases hir : i = r
        · subst hir
          exact (contractColumn_merged D hrs c ⟨j, hjc⟩).2 (Or.inl hDij)
        · exact (contractColumn_unmerged D his hir c ⟨j, hjc⟩).2 hDij
    · intro i hi i' hi' hii
      rw [Finset.mem_coe, mem_rowNeighborsOn] at hi hi'
      obtain ⟨j₁, hj₁, h1⟩ := hi
      obtain ⟨j₂, hj₂, h2⟩ := hi'
      rw [Finset.mem_singleton] at hj₁ hj₂
      rw [hj₁] at h1
      rw [hj₂] at h2
      beta_reduce at hii
      by_cases his : i = s <;> by_cases his' : i' = s
      · rw [his, his']
      · rw [dite_eq_left his, dite_eq_right his'] at hii
        have hri : r = i' := congrArg Subtype.val hii
        exact absurd (hcommon j (hri ▸ h2) (his ▸ h1)) hjc
      · rw [dite_eq_right his, dite_eq_left his'] at hii
        have hri : i = r := congrArg Subtype.val hii
        exact absurd (hcommon j (hri ▸ h1) (his' ▸ h2)) hjc
      · rw [dite_eq_right his, dite_eq_right his'] at hii
        exact congrArg Subtype.val hii
  exact isCycleSupport_of_degree_le_two (by omega) hD.1 hrowD hcolD

/-- A fully indecomposable support whose transpose is a cycle support is a cycle support:
both are 2-regular. -/
theorem isCycleSupport_of_transposeSupport {n : ℕ} (hn : 2 ≤ n) {D : Fin n → Fin n → Prop}
    (hFI : FullyIndecomposable D) (h : IsCycleSupport (transposeSupport D)) :
    IsCycleSupport D :=
  isCycleSupport_of_two_regular hFI (fun i => h.columnDegreeOn_eq_two hn i)
    (fun j => h.rowDegreeOn_eq_two hn j)

/-- **The contraction keeps a non-cycle support non-cycle.**  Let `A` minimize the permanent
on the face of a nearly decomposable support `D` of order `m + 1 ≥ 3` that is not a cycle
support, and let `c` be a degree-two column of `D` meeting the rows `r ≠ s`.  Then the
support of the contracted matrix `C(A)` is not a cycle support. -/
theorem not_isCycleSupport_contractMatrix {m : ℕ} (hm : 2 ≤ m)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    (hnc : ¬IsCycleSupport D) {A : Square (m + 1)} (hA : FaceMinimizer D A)
    {r s c : Fin (m + 1)} (hrs : r ≠ s) (hrc : D r c) (hsc : D s c)
    (hdeg : columnDegreeOn D c = 2) :
    ¬IsCycleSupport (support (contractMatrix A r s c)) := by
  intro hcyc
  apply hnc
  have hsupp : support A = D := faceMinimizer_support_eq hD hA
  have hrel : ∀ i j, support (contractMatrix A r s c) i j ↔
      contractColumn D r s c (finSuccAboveEquiv s i) (finSuccAboveEquiv c j) := by
    intro i j
    rw [← hsupp]
    exact support_contractMatrix_iff hA.1.1.1 r s c i j
  refine isCycleSupport_of_contractColumn hm hD hrs hrc hsc hdeg (fun i => ?_) (fun j => ?_)
  · have h1 := columnDegreeOn_relabel (finSuccAboveEquiv c) (finSuccAboveEquiv s)
      (S := fun j i => support (contractMatrix A r s c) i j)
      (T := fun j i => contractColumn D r s c i j) (fun b a => hrel a b)
      ((finSuccAboveEquiv s).symm i)
    rw [Equiv.apply_symm_apply] at h1
    have h2 := hcyc.rowDegreeOn_eq_two hm ((finSuccAboveEquiv s).symm i)
    exact le_of_eq (h1.symm.trans h2)
  · have h1 := columnDegreeOn_relabel (finSuccAboveEquiv s) (finSuccAboveEquiv c) hrel
      ((finSuccAboveEquiv c).symm j)
    rw [Equiv.apply_symm_apply] at h1
    exact le_of_eq (h1.symm.trans (hcyc.columnDegreeOn_eq_two hm _))

/-- **The contraction branch with the constant `32/27`, column form.**  Let `A` minimize the
permanent on the face of a nearly decomposable support `D` of order `m + 1 ≥ 3` that is not
a cycle support, and let a degree-two column of `D` have a nearly decomposable contraction.
If the gap bound holds at order `m`, then `per A ≥ (32/27) · 2^(-m)`: indeed
`2 per A = per C(A) ≥ (32/27) · 2^(1-m)`, the support of `C(A)` being nearly decomposable
and not a cycle support. -/
theorem contraction_gap_column {m : ℕ} (hm : 2 ≤ m) (hIH : GapAt m)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    (hnc : ¬IsCycleSupport D) {A : Square (m + 1)} (hA : FaceMinimizer D A)
    {r s c : Fin (m + 1)} (hrs : r ≠ s) (hrc : D r c) (hsc : D s c)
    (hdeg : columnDegreeOn D c = 2)
    (hND : NearlyDecomposableOn (contractColumn D r s c)) :
    32 / 27 * foreggerTarget (m + 1) ≤ permanent A := by
  obtain ⟨hDS, hNDc, hper⟩ := faceMinimizer_contraction_nd hD hA hrs hrc hsc hdeg hND
  have hB := hIH _ hNDc (not_isCycleSupport_contractMatrix hm hD hnc hA hrs hrc hsc hdeg) _
    (inFace_support hDS)
  rw [hper, ← two_mul_foreggerTarget_succ (by omega : 1 ≤ m)] at hB
  linarith

/-- **The contraction branch with the constant `32/27`, row form**, by transposition. -/
theorem contraction_gap_row {m : ℕ} (hm : 2 ≤ m) (hIH : GapAt m)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    (hnc : ¬IsCycleSupport D) {A : Square (m + 1)} (hA : FaceMinimizer D A)
    {r c d : Fin (m + 1)} (hcd : c ≠ d) (hrc : D r c) (hrd : D r d)
    (hdeg : rowDegreeOn D r = 2)
    (hND : NearlyDecomposableOn (contractRow D r c d)) :
    32 / 27 * foreggerTarget (m + 1) ≤ permanent A := by
  have h := contraction_gap_column hm hIH (nearlyDecomposable_transposeSupport hD)
    (fun hc => hnc (isCycleSupport_of_transposeSupport (by omega) hD.1 hc))
    (faceMinimizer_transpose hA) hcd (show transposeSupport D c r from hrc)
    (show transposeSupport D d r from hrd) hdeg
    ((nearlyDecomposableOn_contractRow_iff D r c d).1 hND)
  rwa [permanent_transpose] at h

end UniformGap
