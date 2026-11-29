import UniformGap.Charges

/-!
# The terminal branch with the constant `32/27`

Lavi's terminal branch (Section 7 of the preprint, `LaviSection2.terminal_gap_pos`) shows
that the normalized gap `G_{H,L(H)}(x)` of a terminal core is positive at every positive
core flow.  Here the same case analysis gives the explicit bound

  `G_{H,L(H)}(x) ≥ log (32/27)`

(`terminal_gap_ge`), under an induction hypothesis that is stronger than Lavi's: instead of
the Foregger bound in smaller orders, it is the bound `per ≥ (32/27) · 2^(1-m)` on the face
of every nearly decomposable support of smaller order `m` that is not a cycle support.

The four cases:

* order one: Lavi's (7.2) (`gap_ge_order_one`);
* order two: the three charges (`gap_ge_order_two`);
* order at least three, no nontrivial tight cut: Lavi's bound `log (8192/6561)`
  (`LaviSection2.gap_ge_cutFree`);
* order at least three with a nontrivial tight cut: Lavi's (4.5), (6.1) and Lemma 6.3
  bound the gap below by the gap `G_R` of the remainder `R`, a canonical expansion of
  smaller order.  Lavi uses `G_R ≥ 0`.  The new observation is that `R` is never a cycle
  support, because a vertex of the remainder other than the marker keeps all of its (at
  least three) occurrences and so has degree at least three in `R`
  (`three_le_rowDegreeOn_expSupport`, `three_le_columnDegreeOn_expSupport`).  The stronger
  induction hypothesis then gives `G_R ≥ log (32/27)` (`canonical_gap_ge`).

`terminal_interior_gap` is the conclusion for matrices: at an interior point `A` of the face
of a terminal nearly decomposable support of order `n ≥ 3`, `per A ≥ (32/27) · 2^(1-n)`.
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- The induction hypothesis of the gap theorem below order `N`: on the face of every nearly
decomposable support of order `m < N` that is not a cycle support, the permanent is at least
`(32/27) · 2^(1-m)`. -/
def GapBelow (N : ℕ) : Prop :=
  ∀ m, m < N → ∀ D : Fin m → Fin m → Prop, NearlyDecomposable D → ¬IsCycleSupport D →
    ∀ A : Square m, InFace D A → 32 / 27 * foreggerTarget m ≤ permanent A

theorem GapBelow.mono {N N' : ℕ} (h : GapBelow N) (hle : N' ≤ N) : GapBelow N' :=
  fun m hm => h m (lt_of_lt_of_le hm hle)

section Cores

variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
  [DecidableEq U] [DecidableEq V] [DecidableEq E] {row : E → U} {col : E → V}

/-! ### A hub of the core is a hub of the canonical expansion -/

/-- In the canonical expansion `D_can(H)` of an FI core, a core row keeps one neighbour for
each of its occurrences: a long occurrence gives its private column, and the direct
occurrences at one row go to distinct columns, because parallel occurrences are removable.
So a row with at least three occurrences has degree at least three in `D_can(H)`. -/
theorem three_le_rowDegreeOn_expSupport (hFI : CoreFI row col univ) {n : ℕ}
    (eR : Fin n ≃ U ⊕ ↥(removableSet row col univ))
    (eC : Fin n ≃ V ⊕ ↥(removableSet row col univ)) {u : U}
    (hu : 3 ≤ (rowSet row u).card) :
    3 ≤ rowDegreeOn (expSupport row col (removableSet row col univ) eR eC)
      (eR.symm (Sum.inl u)) := by
  classical
  let g : E → Fin n := fun e =>
    if h : e ∈ removableSet row col univ then eC.symm (Sum.inr ⟨e, h⟩)
    else eC.symm (Sum.inl (col e))
  unfold rowDegreeOn
  refine hu.trans (Finset.card_le_card_of_injOn g ?_ ?_)
  · intro e he
    have hrow : row e = u := mem_rowSet.1 he
    rw [Finset.mem_coe, mem_rowNeighborsOn]
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    rw [expSupport_iff_expAdj, Equiv.apply_symm_apply]
    by_cases h : e ∈ removableSet row col univ
    · simp only [g, dite_eq_left h, Equiv.apply_symm_apply]
      exact hrow
    · simp only [g, dite_eq_right h, Equiv.apply_symm_apply]
      exact ⟨e, mem_univ _, h, hrow, rfl⟩
  · intro e he e' he' hgg
    have hrow : row e = u := mem_rowSet.1 he
    have hrow' : row e' = u := mem_rowSet.1 he'
    by_contra hne
    by_cases h : e ∈ removableSet row col univ <;> by_cases h' : e' ∈ removableSet row col univ
    · simp only [g, dite_eq_left h, dite_eq_left h'] at hgg
      exact hne (congrArg Subtype.val (Sum.inr.inj (eC.symm.injective hgg)))
    · simp only [g, dite_eq_left h, dite_eq_right h'] at hgg
      exact Sum.inr_ne_inl (eC.symm.injective hgg)
    · simp only [g, dite_eq_right h, dite_eq_left h'] at hgg
      exact Sum.inl_ne_inr (eC.symm.injective hgg)
    · simp only [g, dite_eq_right h, dite_eq_right h'] at hgg
      have hc : col e = col e' := Sum.inl.inj (eC.symm.injective hgg)
      exact h ((mem_removableSet row col).2 ⟨mem_univ _, coreFI_erase_of_parallel hFI
        (mem_univ e) (mem_univ e') (Ne.symm hne) ⟨hrow'.trans hrow.symm, hc.symm⟩⟩)

/-- Column form of `three_le_rowDegreeOn_expSupport`: a core column with at least three
occurrences has degree at least three in `D_can(H)`. -/
theorem three_le_columnDegreeOn_expSupport (hFI : CoreFI row col univ) {n : ℕ}
    (eR : Fin n ≃ U ⊕ ↥(removableSet row col univ))
    (eC : Fin n ≃ V ⊕ ↥(removableSet row col univ)) {v : V}
    (hv : 3 ≤ ((univ : Finset E).filter fun e => col e = v).card) :
    3 ≤ columnDegreeOn (expSupport row col (removableSet row col univ) eR eC)
      (eC.symm (Sum.inl v)) := by
  classical
  let g : E → Fin n := fun e =>
    if h : e ∈ removableSet row col univ then eR.symm (Sum.inr ⟨e, h⟩)
    else eR.symm (Sum.inl (row e))
  unfold columnDegreeOn
  refine hv.trans (Finset.card_le_card_of_injOn g ?_ ?_)
  · intro e he
    have hcol : col e = v := (Finset.mem_filter.1 he).2
    rw [Finset.mem_coe, mem_rowNeighborsOn]
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    rw [expSupport_iff_expAdj, Equiv.apply_symm_apply]
    by_cases h : e ∈ removableSet row col univ
    · simp only [g, dite_eq_left h, Equiv.apply_symm_apply]
      exact hcol
    · simp only [g, dite_eq_right h, Equiv.apply_symm_apply]
      exact ⟨e, mem_univ _, h, rfl, hcol⟩
  · intro e he e' he' hgg
    have hcol : col e = v := (Finset.mem_filter.1 he).2
    have hcol' : col e' = v := (Finset.mem_filter.1 he').2
    by_contra hne
    by_cases h : e ∈ removableSet row col univ <;> by_cases h' : e' ∈ removableSet row col univ
    · simp only [g, dite_eq_left h, dite_eq_left h'] at hgg
      exact hne (congrArg Subtype.val (Sum.inr.inj (eR.symm.injective hgg)))
    · simp only [g, dite_eq_left h, dite_eq_right h'] at hgg
      exact Sum.inr_ne_inl (eR.symm.injective hgg)
    · simp only [g, dite_eq_right h, dite_eq_left h'] at hgg
      exact Sum.inl_ne_inr (eR.symm.injective hgg)
    · simp only [g, dite_eq_right h, dite_eq_right h'] at hgg
      have hr : row e = row e' := Sum.inl.inj (eR.symm.injective hgg)
      exact h ((mem_removableSet row col).2 ⟨mem_univ _, coreFI_erase_of_parallel hFI
        (mem_univ e) (mem_univ e') (Ne.symm hne) ⟨hr.symm, hcol'.trans hcol.symm⟩⟩)

/-- **A canonical expansion with a hub is not a cycle support.**  If some row or some column
of an FI core `H` carries at least three occurrences, then `D_can(H)`, of order `n ≥ 2`, is
not a cycle support: a cycle support is 2-regular. -/
theorem not_isCycleSupport_expSupport (hFI : CoreFI row col univ) {n : ℕ} (hn : 2 ≤ n)
    (eR : Fin n ≃ U ⊕ ↥(removableSet row col univ))
    (eC : Fin n ≃ V ⊕ ↥(removableSet row col univ))
    (hhub : (∃ u, 3 ≤ (rowSet row u).card) ∨
      ∃ v, 3 ≤ ((univ : Finset E).filter fun e => col e = v).card) :
    ¬IsCycleSupport (expSupport row col (removableSet row col univ) eR eC) := by
  intro hcyc
  rcases hhub with ⟨u, hu⟩ | ⟨v, hv⟩
  · have h2 := hcyc.rowDegreeOn_eq_two hn (eR.symm (Sum.inl u))
    have h3 := three_le_rowDegreeOn_expSupport hFI eR eC hu
    omega
  · have h2 := hcyc.columnDegreeOn_eq_two hn (eC.symm (Sum.inl v))
    have h3 := three_le_columnDegreeOn_expSupport hFI eR eC hv
    omega

/-! ### The gap of a canonical remainder -/

/-- **`G_R ≥ log (32/27)` for a canonical remainder with a hub.**  Let `H` be a balanced FI
core of order at least two with a row or a column carrying at least three occurrences, whose
canonical expansion `D_can(H)` has order `h + |L(H)| < N`, and assume the gap bound below
order `N`.  Then `G_{H,L(H)}(x) ≥ log (32/27)` at every feasible flow `x`.

Lavi's `canonical_gap_nonneg` is the same statement with `0` in place of `log (32/27)`, from
the Foregger bound; the hub is what excludes the cycle supports, for which the gap bound
fails. -/
theorem canonical_gap_ge {N : ℕ} (hIH : GapBelow N)
    (hbal : Fintype.card U = Fintype.card V) (hFI : CoreFI row col univ)
    (h2 : 2 ≤ Fintype.card U) (hlt : Fintype.card U + (removableSet row col univ).card < N)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ)
    (hhub : (∃ u, 3 ≤ (rowSet row u).card) ∨
      ∃ v, 3 ≤ ((univ : Finset E).filter fun e => col e = v).card) :
    log (32 / 27) ≤ normalizedGap row col (removableSet row col univ) x := by
  have hcR : Fintype.card (U ⊕ ↥(removableSet row col univ)) =
      Fintype.card U + (removableSet row col univ).card := by
    rw [Fintype.card_sum, Fintype.card_coe]
  have hcC : Fintype.card (V ⊕ ↥(removableSet row col univ)) =
      Fintype.card U + (removableSet row col univ).card := by
    rw [Fintype.card_sum, Fintype.card_coe, hbal]
  exact gap_ge_of_face_bound _ (Fintype.equivFinOfCardEq hcR).symm
    (Fintype.equivFinOfCardEq hcC).symm hμ (by omega) (by norm_num)
    (hIH _ hlt _ (nearlyDecomposable_expSupport_canonical hbal hFI h2 _ _)
      (not_isCycleSupport_expSupport hFI (by omega) _ _ hhub))

/-! ### Order at least three with a nontrivial tight cut -/

/-- **Leaf `H₁`.**  Let the closed factor `H₁` (marker column) of a nontrivial cut of a
balanced FI core `H` of minimum occurrence degree at least three be a leaf, and let `x` be a
positive feasible flow of `H`.  If the gap `G_R` of the remainder `R = D_can(H₂)` is at
least `c` at the inherited flow, then `G_{H,L(H)}(x) > c`: for a leaf of
order at least three, (4.5) reads `G = G_B + G_R` with `G_B ≥ log (8192/6561) > 0` by (6.1); for a
leaf of order two, `G - G_R = G_B - ∑_{e ∈ N} δ(x_e) > 0` by Lemma 6.3. -/
theorem gap_gt_of_leaf₁ (K : ShoreCut row col)
    (hbal : Fintype.card U = Fintype.card V) (hFI : CoreFI row col univ)
    (hmin : MinOccDegreeThree row col univ)
    (hnt₁ : 3 ≤ Fintype.card K.U₁ + Fintype.card K.V₁)
    (hnt₂ : 3 ≤ Fintype.card K.U₂ + Fintype.card K.V₂) (hcut : CutFree K.row₁ K.col₁)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) (hpos : ∀ e, 0 < x e)
    {c : ℝ} (hGR : c ≤
      normalizedGap K.row₂ K.col₂ (removableSet K.row₂ K.col₂ univ) (K.flow₂ x)) :
    c < normalizedGap row col (removableSet row col univ) x := by
  have hc : Fintype.card K.U₁ = Fintype.card K.V₁ + 1 := K.card
  rcases Nat.lt_or_ge (Fintype.card K.U₁) 3 with hlt | hge
  · obtain ⟨-, -, h63⟩ :=
      K.lavi_lemma_6_3 hbal hFI hmin.1 hmin.2 hnt₂ (by omega) hμ hpos
    rw [K.lavi_eq_4_5 hbal hFI ⟨μ, hμ⟩]
    linarith
  · obtain ⟨h61, -, h45⟩ :=
      K.lavi_eq_6_1 gurvitsCapacityInequality hbal hFI hge hcut ⟨μ, hμ⟩
    have hlog : 0 < Real.log (8192 / 6561 : ℝ) := Real.log_pos (by norm_num)
    rw [h45]
    linarith

/-- **Leaf `H₂`.**  As `gap_gt_of_leaf₁`, with the leaf `H₂` (marker row) and the remainder
`R = D_can(H₁)`. -/
theorem gap_gt_of_leaf₂ (K : ShoreCut row col)
    (hbal : Fintype.card U = Fintype.card V) (hFI : CoreFI row col univ)
    (hmin : MinOccDegreeThree row col univ)
    (hnt₁ : 3 ≤ Fintype.card K.U₁ + Fintype.card K.V₁)
    (hnt₂ : 3 ≤ Fintype.card K.U₂ + Fintype.card K.V₂) (hcut : CutFree K.row₂ K.col₂)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) (hpos : ∀ e, 0 < x e)
    {c : ℝ} (hGR : c ≤
      normalizedGap K.row₁ K.col₁ (removableSet K.row₁ K.col₁ univ) (K.flow₁ x)) :
    c < normalizedGap row col (removableSet row col univ) x := by
  have hc : Fintype.card K.V₂ = Fintype.card K.U₂ + 1 := K.card_V₂ hbal
  have hord : Fintype.card (Unit ⊕ K.U₂) = Fintype.card K.U₂ + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, add_comm]
  rcases Nat.lt_or_ge (Fintype.card (Unit ⊕ K.U₂)) 3 with hlt | hge
  · obtain ⟨-, -, h63⟩ :=
      K.lavi_lemma_6_3' hbal hFI hmin.1 hmin.2 hnt₁ (by omega) hμ hpos
    rw [K.lavi_eq_4_5' hbal hFI ⟨μ, hμ⟩]
    linarith
  · obtain ⟨h61, -, h45⟩ :=
      K.lavi_eq_6_1' gurvitsCapacityInequality hbal hFI hge hcut ⟨μ, hμ⟩
    have hlog : 0 < Real.log (8192 / 6561 : ℝ) := Real.log_pos (by norm_num)
    rw [h45]
    linarith

/-- **Core with a nontrivial tight cut.**  Let `H` be a balanced FI core of minimum
occurrence degree at least three with a nontrivial tight cut, and let `x` be a positive
feasible flow of `H`.  Assume the gap bound below order `n = h + |L(H)|`.  Then
`G_{H,L(H)}(x) > log (32/27)`.

A minimum nontrivial tight shore closes to a leaf (Lemma 6.2).  The canonical expansion of
the other factor is a nearly decomposable remainder of smaller order, and it has a hub: a
vertex of the remainder other than the marker keeps its occurrences
(`ShoreCut.card_colSet₂`, `ShoreCut.card_rowSet₁`).  So `canonical_gap_ge` applies to the
remainder, and `gap_gt_of_leaf₁`, `gap_gt_of_leaf₂` conclude. -/
theorem gap_gt_tightCut (hbal : Fintype.card U = Fintype.card V) (hFI : CoreFI row col univ)
    (hmin : MinOccDegreeThree row col univ) (hex : ∃ R C, IsNontrivialShore row col R C)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) (hpos : ∀ e, 0 < x e)
    (hIH : GapBelow (Fintype.card U + (removableSet row col univ).card)) :
    log (32 / 27) < normalizedGap row col (removableSet row col univ) x := by
  obtain ⟨u⟩ : Nonempty U := by
    obtain ⟨R, C, hRC⟩ := hex
    have hk := three_le_card_of_nontrivialShore hbal hRC
    exact Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e, -, -⟩ := hFI.2 u
  have : Nonempty E := ⟨e⟩
  obtain ⟨K, hnt₁, hnt₂, hcut₁ | hcut₂⟩ :=
    lavi_lemma_6_2 hbal (covered_of_positive_flow hμ hpos) hex
  · -- the leaf is `H₁`, the remainder is `D_can(H₂)`; a column of `S₂` is a hub
    have hV₂ : 0 < Fintype.card K.V₂ := by
      have := K.card_V₂ hbal
      omega
    obtain ⟨w⟩ : Nonempty K.V₂ := Fintype.card_pos_iff.1 hV₂
    have hw : 3 ≤ ((univ : Finset K.E₂).filter fun e => K.col₂ e = w).card := by
      rw [K.card_colSet₂ w]
      exact hmin.2 w.1
    exact gap_gt_of_leaf₁ K hbal hFI hmin hnt₁ hnt₂ hcut₁ hμ hpos
      (canonical_gap_ge hIH (K.card_factor₂ hbal) (K.coreFI_factors hbal hFI).2
        (K.two_le_card_factor₂ hbal hnt₂)
        (K.remainder_lt₁ hbal hFI hmin hnt₁ hnt₂ hcut₁ hμ hpos) (K.isCoreLaw_push₂ hμ)
        (Or.inr ⟨w, hw⟩))
  · -- the leaf is `H₂`, the remainder is `D_can(H₁)`; a row of `S₁` is a hub
    have hU₁ : 0 < Fintype.card K.U₁ := by
      have : Fintype.card K.U₁ = Fintype.card K.V₁ + 1 := K.card
      omega
    obtain ⟨w⟩ : Nonempty K.U₁ := Fintype.card_pos_iff.1 hU₁
    have hw : 3 ≤ (rowSet K.row₁ w).card := by
      rw [K.card_rowSet₁ w]
      exact hmin.1 w.1
    exact gap_gt_of_leaf₂ K hbal hFI hmin hnt₁ hnt₂ hcut₂ hμ hpos
      (canonical_gap_ge hIH K.card_factor₁ (K.coreFI_factors hbal hFI).1
        (K.two_le_card_factor₁ hnt₁)
        (K.remainder_lt₂ hbal hFI hmin hnt₁ hnt₂ hcut₂ hμ hpos) (K.isCoreLaw_push₁ hμ)
        (Or.inl ⟨w, hw⟩))

/-! ### Assembly -/

/-- **The terminal branch at the core level, with the constant `32/27`.**  Let `H` be a
balanced FI occurrence core of order `h ≥ 1` and minimum occurrence degree at least three,
and let `x` be a positive feasible flow of `H`.  Assume the gap bound below order
`n = h + |L(H)|`, the order of `D_can(H)`.  Then `G_{H,L(H)}(x) ≥ log (32/27)`. -/
theorem terminal_gap_ge (hbal : Fintype.card U = Fintype.card V) (hU : 1 ≤ Fintype.card U)
    (hFI : CoreFI row col univ) (hmin : MinOccDegreeThree row col univ)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) (hpos : ∀ e, 0 < x e)
    (hIH : GapBelow (Fintype.card U + (removableSet row col univ).card)) :
    log (32 / 27) ≤ normalizedGap row col (removableSet row col univ) x := by
  rcases Nat.lt_or_ge (Fintype.card U) 3 with hlt | hk
  · rcases Nat.lt_or_ge (Fintype.card U) 2 with h1 | h2
    · exact gap_ge_order_one hbal (by omega) hmin hμ
    · exact gap_ge_order_two hbal (by omega) hFI hmin hμ
  by_cases hcut : CutFree row col
  · exact log_32_27_le.trans
      (gap_ge_cutFree gurvitsCapacityInequality hbal hFI hcut hk ⟨μ, hμ⟩)
  · refine (gap_gt_tightCut hbal hFI hmin ?_ hμ hpos hIH).le
    by_contra h
    exact hcut fun R C hRC => h ⟨R, C, hRC⟩

end Cores

/-- **The terminal branch at interior points, with the constant `32/27`.**  Let `D` be a
terminal nearly decomposable support of order `m + 1 ≥ 3`, and let `A ∈ Ω(D)` have support
exactly `D`.  Assume the gap bound below order `m + 1`.  Then
`per A ≥ (32/27) · 2^(-m)`. -/
theorem terminal_interior_gap {m : ℕ} (hn : 3 ≤ m + 1)
    (D : Fin (m + 1) → Fin (m + 1) → Prop) (hND : NearlyDecomposable D) (hterm : Terminal D)
    {A : Square (m + 1)} (hA : InFace D A) (hfull : ∀ i j, D i j → A i j ≠ 0)
    (hIH : GapBelow (m + 1)) :
    32 / 27 * foreggerTarget (m + 1) ≤ permanent A := by
  obtain ⟨U, V, E, iU, iV, iE, dU, dV, dE, row, col, hbal, hFI, hmin, eR, eC, hiso⟩ :=
    lavi_lemma_2_5_univ hn D hND hterm
  have hAexp : InFace (expSupport row col (removableSet row col univ) eR eC) A :=
    ⟨hA.1, fun i j h => (hiso i j).1 (hA.2 i j h)⟩
  have hpos := liftFlow_pos _ eR eC hAexp fun i j h => hfull i j ((hiso i j).2 h)
  obtain ⟨μ, hμ⟩ := exists_isCoreLaw_liftFlow _ eR eC hAexp
  have hcard : m + 1 = Fintype.card U + (removableSet row col univ).card :=
    (lavi_eq_3_7 eR eC ⟨μ, hμ⟩).2
  have hU : 1 ≤ Fintype.card U := by
    rcases eR 0 with u | ℓ
    · exact Fintype.card_pos_iff.2 ⟨u⟩
    · exact Fintype.card_pos_iff.2 ⟨row ℓ.1⟩
  have hgap := terminal_gap_ge hbal hU hFI hmin hμ hpos (hIH.mono (by omega))
  have hexp : (32 / 27 : ℝ) ≤ Real.exp (normalizedGap row col (removableSet row col univ)
      (liftFlow row col (removableSet row col univ) eR eC A)) := by
    rw [← Real.exp_log (show (0 : ℝ) < 32 / 27 by norm_num)]
    exact Real.exp_le_exp.2 hgap
  calc 32 / 27 * foreggerTarget (m + 1) = foreggerTarget (m + 1) * (32 / 27) := mul_comm _ _
    _ ≤ foreggerTarget (m + 1) * Real.exp (normalizedGap row col (removableSet row col univ)
          (liftFlow row col (removableSet row col univ) eR eC A)) :=
        mul_le_mul_of_nonneg_left hexp (foreggerTarget_pos _).le
    _ ≤ permanent A := permanent_ge_exp_gap _ eR eC hAexp

end UniformGap
