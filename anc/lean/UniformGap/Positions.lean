import UniformGap.SecondGapCores

/-!
# Counting positions

`positions D` is the number of positions of a support `D`, counted by rows.  A nearly
decomposable support of order `n` has at least `2n` positions, exactly `2n` for a cycle
support and exactly `2n + 1` for a theta graph; the second gap concerns the supports with at
least `2n + 2`.  This file shows that this class is stable under the steps of the induction:

* `positions_le_positions_contractMatrix`: a contraction at a degree-two column removes at
  most two positions (in fact exactly two), while the order drops by one;
* `positions_ge_of_two_hub_rows`, `positions_ge_of_two_hub_cols`: a fully indecomposable
  support with two rows, or two columns, of degree at least three has at least `2n + 2`
  positions;
* `four_le_card_of_positions_order_one`: the canonical expansion of the core of order one
  with `q` occurrences has at most `3q` positions and order `1 + q`, so `2n + 2` positions
  force `q ≥ 4`.
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- The number of positions of a support, counted by rows. -/
noncomputable def positions {n : ℕ} (D : Fin n → Fin n → Prop) : ℕ := ∑ i, rowDegreeOn D i

/-- The positions can be counted by columns. -/
theorem positions_eq_sum_columnDegreeOn {n : ℕ} (D : Fin n → Fin n → Prop) :
    positions D = ∑ j, columnDegreeOn D j := by
  classical
  have h1 : ∀ i, rowDegreeOn D i = ∑ j, if D i j then 1 else 0 := by
    intro i
    unfold rowDegreeOn
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp [mem_rowNeighborsOn]
  have h2 : ∀ j, columnDegreeOn D j = ∑ i, if D i j then 1 else 0 := by
    intro j
    unfold columnDegreeOn
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp [mem_rowNeighborsOn]
  unfold positions
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- Transposing a support does not change its number of positions. -/
theorem positions_transposeSupport {n : ℕ} (D : Fin n → Fin n → Prop) :
    positions (transposeSupport D) = positions D := by
  rw [positions_eq_sum_columnDegreeOn D]
  rfl

/-- The positions of the support of a matrix are its nonzero entries. -/
theorem positions_support {n : ℕ} (A : Square n) :
    positions (support A) =
      (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card := by
  classical
  unfold positions
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  unfold rowDegreeOn
  congr 1
  ext j
  simp [mem_rowNeighborsOn, support]

/-- A fully indecomposable support of order `n ≥ 2` with two rows of degree at least three
has at least `2n + 2` positions. -/
theorem positions_ge_of_two_hub_rows {n : ℕ} (hn : 2 ≤ n) {D : Fin n → Fin n → Prop}
    (hFI : FullyIndecomposable D) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (h1 : 3 ≤ rowDegreeOn D i₁) (h2 : 3 ≤ rowDegreeOn D i₂) : 2 * n + 2 ≤ positions D := by
  classical
  unfold positions
  have hall : ∀ i, 2 ≤ rowDegreeOn D i := two_le_rowDegreeOn hn hFI
  have hmem : i₂ ∈ (univ : Finset (Fin n)).erase i₁ :=
    Finset.mem_erase.2 ⟨hne.symm, mem_univ i₂⟩
  have e1 := Finset.add_sum_erase (univ : Finset (Fin n)) (rowDegreeOn D) (mem_univ i₁)
  have e2 := Finset.add_sum_erase ((univ : Finset (Fin n)).erase i₁) (rowDegreeOn D) hmem
  have hcard : (((univ : Finset (Fin n)).erase i₁).erase i₂).card = n - 2 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (mem_univ i₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hrest : 2 * (n - 2) ≤
      ∑ i ∈ ((univ : Finset (Fin n)).erase i₁).erase i₂, rowDegreeOn D i := by
    have hc : ∑ _i ∈ ((univ : Finset (Fin n)).erase i₁).erase i₂, 2 = 2 * (n - 2) := by
      rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
    rw [← hc]
    exact Finset.sum_le_sum fun i _ => hall i
  omega

/-- Column form of `positions_ge_of_two_hub_rows`. -/
theorem positions_ge_of_two_hub_cols {n : ℕ} (hn : 2 ≤ n) {D : Fin n → Fin n → Prop}
    (hFI : FullyIndecomposable D) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (h1 : 3 ≤ columnDegreeOn D j₁) (h2 : 3 ≤ columnDegreeOn D j₂) :
    2 * n + 2 ≤ positions D := by
  rw [← positions_transposeSupport]
  exact positions_ge_of_two_hub_rows hn (fullyIndecomposable_transposeSupport hFI) hne h1 h2

/-! ### Contraction -/

/-- The merged row of a contraction: if the rows `r ≠ s` share only the column `c`, then
`deg r + deg s ≤ deg (merged row) + 2`. -/
theorem rowDegreeOn_add_le_contractColumn_merged {m : ℕ}
    {D : Fin (m + 1) → Fin (m + 1) → Prop} {r s c : Fin (m + 1)} (hrs : r ≠ s) (hrc : D r c)
    (hcommon : ∀ j, D r j → D s j → j = c) :
    rowDegreeOn D r + rowDegreeOn D s ≤
      rowDegreeOn (contractColumn D r s c) (⟨r, hrs⟩ : Drop s) + 2 := by
  classical
  unfold rowDegreeOn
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
  have hcard : (rowNeighborsOn (contractColumn D r s c) {(⟨r, hrs⟩ : Drop s)}).card =
      ((rowNeighborsOn D {r} ∪ rowNeighborsOn D {s}).erase c).card := by
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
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

/-- A row other than the two merged ones keeps its degree in a contraction at a column that
meets only the rows `r`, `s`. -/
theorem rowDegreeOn_contractColumn_unmerged {m : ℕ}
    {D : Fin (m + 1) → Fin (m + 1) → Prop} {r s c : Fin (m + 1)}
    (hpair : ∀ i, D i c ↔ i = r ∨ i = s) {i : Fin (m + 1)} (hir : i ≠ r) (his : i ≠ s) :
    rowDegreeOn (contractColumn D r s c) (⟨i, his⟩ : Drop s) = rowDegreeOn D i := by
  classical
  unfold rowDegreeOn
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

/-- A contraction at a degree-two column of a nearly decomposable support of order at least
three removes at most two positions. -/
theorem positions_le_contractColumn {m : ℕ} (hm : 2 ≤ m)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    {r s c : Fin (m + 1)} (hrs : r ≠ s) (hrc : D r c) (hsc : D s c)
    (hdeg : columnDegreeOn D c = 2) :
    positions D ≤ (∑ i : Drop s, rowDegreeOn (contractColumn D r s c) i) + 2 := by
  classical
  have hpair := column_neighbors_eq_pair_of_degree_two D hrs hrc hsc hdeg
  have hcommon : ∀ j, D r j → D s j → j = c := fun j h1 h2 =>
    nearlyDecomposable_common_neighbor_unique (by omega) hD hrs hrc hsc h1 h2
  have hmerged := rowDegreeOn_add_le_contractColumn_merged hrs hrc hcommon
  unfold positions
  have e1 := Finset.add_sum_erase (univ : Finset (Fin (m + 1))) (rowDegreeOn D) (mem_univ s)
  have e2 : ∑ i ∈ (univ : Finset (Fin (m + 1))).erase s, rowDegreeOn D i =
      ∑ i : Drop s, rowDegreeOn D i.1 :=
    Finset.sum_subtype ((univ : Finset (Fin (m + 1))).erase s) (fun x => by simp)
      (rowDegreeOn D)
  have e3 := Finset.add_sum_erase (univ : Finset (Drop s)) (fun i : Drop s => rowDegreeOn D i.1)
    (mem_univ (⟨r, hrs⟩ : Drop s))
  have e4 := Finset.add_sum_erase (univ : Finset (Drop s))
    (rowDegreeOn (contractColumn D r s c)) (mem_univ (⟨r, hrs⟩ : Drop s))
  have e5 : ∑ i ∈ (univ : Finset (Drop s)).erase ⟨r, hrs⟩, rowDegreeOn D i.1 =
      ∑ i ∈ (univ : Finset (Drop s)).erase ⟨r, hrs⟩,
        rowDegreeOn (contractColumn D r s c) i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i.1 ≠ r := fun h => (Finset.mem_erase.1 hi).1 (Subtype.ext h)
    exact (rowDegreeOn_contractColumn_unmerged hpair hir i.2).symm
  simp only at e3
  omega

/-- **A contraction removes at most two positions.**  Let `A` minimize the permanent on the
face of a nearly decomposable support `D` of order `m + 1 ≥ 3`, and let `c` be a degree-two
column of `D` meeting the rows `r ≠ s`.  Then the support of the contracted matrix `C(A)`,
of order `m`, has at least `positions D - 2` positions. -/
theorem positions_le_positions_contractMatrix {m : ℕ} (hm : 2 ≤ m)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    {A : Square (m + 1)} (hA : FaceMinimizer D A) {r s c : Fin (m + 1)} (hrs : r ≠ s)
    (hrc : D r c) (hsc : D s c) (hdeg : columnDegreeOn D c = 2) :
    positions D ≤ positions (support (contractMatrix A r s c)) + 2 := by
  have hsupp : support A = D := faceMinimizer_support_eq hD hA
  have hrel : ∀ i j, support (contractMatrix A r s c) i j ↔
      contractColumn D r s c (finSuccAboveEquiv s i) (finSuccAboveEquiv c j) := by
    intro i j
    rw [← hsupp]
    exact support_contractMatrix_iff hA.1.1.1 r s c i j
  have hrow : ∀ i : Fin m, rowDegreeOn (support (contractMatrix A r s c)) i =
      rowDegreeOn (contractColumn D r s c) (finSuccAboveEquiv s i) := fun i =>
    columnDegreeOn_relabel (finSuccAboveEquiv c) (finSuccAboveEquiv s)
      (S := fun j i => support (contractMatrix A r s c) i j)
      (T := fun j i => contractColumn D r s c i j) (fun b a => hrel a b) i
  have hsum : positions (support (contractMatrix A r s c)) =
      ∑ i : Drop s, rowDegreeOn (contractColumn D r s c) i := by
    unfold positions
    rw [Finset.sum_congr rfl fun i _ => hrow i]
    exact Equiv.sum_comp (finSuccAboveEquiv s) (rowDegreeOn (contractColumn D r s c))
  rw [hsum]
  exact positions_le_contractColumn hm hD hrs hrc hsc hdeg

/-! ### The core of order one -/

section Cores

variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
  [DecidableEq U] [DecidableEq V] [DecidableEq E] {row : E → U} {col : E → V}

/-- **Order one: `2n + 2` positions force four occurrences.**  The canonical expansion of a
core of order one with `q ≥ 2` occurrences has order `1 + q` and at most `3q` positions. -/
theorem four_le_card_of_positions_order_one (hU : Fintype.card U = 1)
    (hE : 2 ≤ Fintype.card E) {n : ℕ}
    (eR : Fin n ≃ U ⊕ ↥(removableSet row col univ))
    (eC : Fin n ≃ V ⊕ ↥(removableSet row col univ))
    (hpos : 2 * n + 2 ≤ positions (expSupport row col (removableSet row col univ) eR eC)) :
    4 ≤ Fintype.card E := by
  classical
  have hL : removableSet row col univ = univ := removableSet_eq_univ_order_one hU hE
  have hcardL : Fintype.card ↥(removableSet row col univ) = Fintype.card E := by
    rw [Fintype.card_coe, hL, Finset.card_univ]
  have hn : n = 1 + Fintype.card E := by
    have h := Fintype.card_congr eR
    rw [Fintype.card_fin, Fintype.card_sum, hU, hcardL] at h
    exact h
  -- a core row is adjacent only to private columns
  have hb1 : ∀ u : U, rowDegreeOn (expSupport row col (removableSet row col univ) eR eC)
      (eR.symm (Sum.inl u)) ≤ Fintype.card E := by
    intro u
    unfold rowDegreeOn
    rw [← hcardL, ← Finset.card_univ]
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le
      (f := fun ℓ : ↥(removableSet row col univ) => eC.symm (Sum.inr ℓ)))
    intro j hj
    rw [mem_rowNeighborsOn] at hj
    obtain ⟨i, hi, hij⟩ := hj
    rw [Finset.mem_singleton] at hi
    rw [hi, expSupport_iff_expAdj, Equiv.apply_symm_apply] at hij
    rcases hcj : eC j with v | ℓ
    · rw [hcj] at hij
      obtain ⟨e, -, heL, -⟩ := hij
      exact absurd ((Finset.ext_iff.1 hL e).2 (mem_univ e)) heL
    · exact Finset.mem_image.2 ⟨ℓ, mem_univ _, by rw [← hcj, Equiv.symm_apply_apply]⟩
  -- a private row has two neighbours
  have hb2 : ∀ ℓ : ↥(removableSet row col univ),
      rowDegreeOn (expSupport row col (removableSet row col univ) eR eC)
        (eR.symm (Sum.inr ℓ)) ≤ 2 := by
    intro ℓ
    unfold rowDegreeOn
    refine (Finset.card_le_card (t := {eC.symm (Sum.inr ℓ), eC.symm (Sum.inl (col ℓ.1))})
      ?_).trans Finset.card_le_two
    intro j hj
    rw [mem_rowNeighborsOn] at hj
    obtain ⟨i, hi, hij⟩ := hj
    rw [Finset.mem_singleton] at hi
    rw [hi, expSupport_iff_expAdj, Equiv.apply_symm_apply] at hij
    rcases hcj : eC j with v | ℓ'
    · rw [hcj] at hij
      have hv : col ℓ.1 = v := hij
      refine Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 ?_))
      rw [hv, ← hcj, Equiv.symm_apply_apply]
    · rw [hcj] at hij
      have hℓ : ℓ = ℓ' := hij
      refine Finset.mem_insert.2 (Or.inl ?_)
      rw [hℓ, ← hcj, Equiv.symm_apply_apply]
  have hsum : positions (expSupport row col (removableSet row col univ) eR eC) =
      ∑ u : U, rowDegreeOn (expSupport row col (removableSet row col univ) eR eC)
          (eR.symm (Sum.inl u)) +
        ∑ ℓ : ↥(removableSet row col univ),
          rowDegreeOn (expSupport row col (removableSet row col univ) eR eC)
            (eR.symm (Sum.inr ℓ)) := by
    unfold positions
    rw [← Equiv.sum_comp eR.symm, Fintype.sum_sum_type]
  have hs1 : ∑ u : U, rowDegreeOn (expSupport row col (removableSet row col univ) eR eC)
      (eR.symm (Sum.inl u)) ≤ Fintype.card E := by
    have h := Finset.sum_le_sum (s := (univ : Finset U)) fun u _ => hb1 u
    rw [Finset.sum_const, Finset.card_univ, hU, one_smul] at h
    exact h
  have hs2 : ∑ ℓ : ↥(removableSet row col univ),
      rowDegreeOn (expSupport row col (removableSet row col univ) eR eC)
        (eR.symm (Sum.inr ℓ)) ≤ 2 * Fintype.card E := by
    have h := Finset.sum_le_sum (s := (univ : Finset ↥(removableSet row col univ)))
      fun ℓ _ => hb2 ℓ
    rw [Finset.sum_const, Finset.card_univ, hcardL, smul_eq_mul, mul_comm] at h
    exact h
  omega

end Cores

end UniformGap
