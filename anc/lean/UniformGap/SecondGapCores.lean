import UniformGap.Gamma

/-!
# The second gap: cores of order two and cores without tight cuts

Two estimates for the normalized gap `G = G_{H,L(H)}(x)` of a core in which every vertex
meets at least three occurrences.

* **Order two** (`gap_ge_order_two_gamma`): `G ≥ log γ` at every feasible flow.  Two bundles
  that share no vertex both have at least two occurrences; they carry the same total flow
  `T`, and `five_charges` applies to `T` and to two occurrences of each.  This bound is
  sharp.
* **Order at least three, no nontrivial tight cut** (`gap_ge_cutFree_strong`):
  `G ≥ log (8192/6561) + log (32/27)`.  Lavi's Corollary 5.2 bounds the gap of the expansion
  in which the occurrences at one row `v` stay direct; making them long adds their charges,
  which sum to at least `log (32/27)` because their flows sum to one.
-/

namespace UniformGap

open LaviSection2 Finset Real

section Cores

variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
  [DecidableEq U] [DecidableEq V] [DecidableEq E] {row : E → U} {col : E → V}

/-- A feasible flow is at most one on every occurrence. -/
theorem flow_le_one {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ)
    (e : E) : x e ≤ 1 := by
  rw [← hμ.rowSet_sum (row e)]
  exact Finset.single_le_sum (fun a _ => hμ.nonneg_edge a) (mem_rowSet.2 rfl)

/-- With two columns `w ≠ w'`, the flows of the two bundles at a row sum to one. -/
theorem bundle_row_split {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ)
    (u : U) {w w' : V} (hww : w ≠ w') (hV : ∀ v : V, v = w ∨ v = w') :
    ∑ e ∈ (univ : Finset E).filter (fun e => row e = u ∧ col e = w), x e +
      ∑ e ∈ (univ : Finset E).filter (fun e => row e = u ∧ col e = w'), x e = 1 := by
  rw [← hμ.rowSet_sum u,
    ← Finset.sum_filter_add_sum_filter_not (rowSet row u) (fun e => col e = w)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hc⟩
      exact ⟨hr, fun h => hww (h.symm.trans hc)⟩
    · rintro ⟨hr, hc⟩
      exact ⟨hr, (hV (col e)).resolve_left hc⟩

/-- With two rows `u ≠ u'`, the flows of the two bundles at a column sum to one. -/
theorem bundle_col_split {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ)
    (w : V) {u u' : U} (huu : u ≠ u') (hU : ∀ a : U, a = u ∨ a = u') :
    ∑ e ∈ (univ : Finset E).filter (fun e => row e = u ∧ col e = w), x e +
      ∑ e ∈ (univ : Finset E).filter (fun e => row e = u' ∧ col e = w), x e = 1 := by
  rw [← hμ.colSet_sum w,
    ← Finset.sum_filter_add_sum_filter_not ((univ : Finset E).filter fun e => col e = w)
      (fun e => row e = u)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hc⟩
      exact ⟨hc, fun h => huu (h.symm.trans hr)⟩
    · rintro ⟨hc, hr⟩
      exact ⟨(hU (row e)).resolve_left hr, hc⟩

omit [Fintype U] [Fintype V] [DecidableEq E] in
/-- With two columns `w ≠ w'`, the two bundles at a row partition its occurrences. -/
theorem bundle_row_card (u : U) {w w' : V} (hww : w ≠ w') (hV : ∀ v : V, v = w ∨ v = w') :
    ((univ : Finset E).filter fun e => row e = u ∧ col e = w).card +
      ((univ : Finset E).filter fun e => row e = u ∧ col e = w').card =
      (rowSet row u).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := rowSet row u) (p := fun e => col e = w)]
  congr 2
  · ext e
    simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  · ext e
    simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hc⟩
      exact ⟨hr, fun h => hww (h.symm.trans hc)⟩
    · rintro ⟨hr, hc⟩
      exact ⟨hr, (hV (col e)).resolve_left hc⟩

omit [Fintype U] [Fintype V] [DecidableEq E] in
/-- With two rows `u ≠ u'`, the two bundles at a column partition its occurrences. -/
theorem bundle_col_card (w : V) {u u' : U} (huu : u ≠ u') (hU : ∀ a : U, a = u ∨ a = u') :
    ((univ : Finset E).filter fun e => row e = u ∧ col e = w).card +
      ((univ : Finset E).filter fun e => row e = u' ∧ col e = w).card =
      ((univ : Finset E).filter fun e => col e = w).card := by
  rw [← Finset.card_filter_add_card_filter_not
    (s := (univ : Finset E).filter fun e => col e = w) (p := fun e => row e = u)]
  congr 2
  · ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  · ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hc⟩
      exact ⟨hc, fun h => huu (h.symm.trans hr)⟩
    · rintro ⟨hc, hr⟩
      exact ⟨(hU (row e)).resolve_left hr, hc⟩

/-- In a core of order two, two bundles that share no vertex and have at least two
occurrences each force `G_{H,L(H)}(x) ≥ log γ` at every feasible flow. -/
theorem gap_ge_of_disjoint_bundles (hU : Fintype.card U = 2) (hV : Fintype.card V = 2)
    (hFI : CoreFI row col univ) {x : E → ℝ} {μ : LMatch row col → ℝ}
    (hμ : IsCoreLaw row col x μ) {u u' : U} {w w' : V} (huu : u ≠ u') (hww : w ≠ w')
    (hUa : ∀ a : U, a = u ∨ a = u') (hVa : ∀ v : V, v = w ∨ v = w')
    (h1 : 2 ≤ ((univ : Finset E).filter fun e => row e = u ∧ col e = w).card)
    (h2 : 2 ≤ ((univ : Finset E).filter fun e => row e = u' ∧ col e = w').card) :
    log gammaC ≤ normalizedGap row col (removableSet row col univ) x := by
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.1 (by omega :
    1 < ((univ : Finset E).filter fun e => row e = u ∧ col e = w).card)
  obtain ⟨g, hg, g', hg', hgg⟩ := Finset.one_lt_card.1 (by omega :
    1 < ((univ : Finset E).filter fun e => row e = u' ∧ col e = w').card)
  obtain ⟨-, her, hec⟩ := Finset.mem_filter.1 he
  obtain ⟨-, hfr, hfc⟩ := Finset.mem_filter.1 hf
  obtain ⟨-, hgr, hgc⟩ := Finset.mem_filter.1 hg
  obtain ⟨-, hg'r, hg'c⟩ := Finset.mem_filter.1 hg'
  have heL : e ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI e).2 ⟨f, hef.symm, hfr.trans her.symm,
      hfc.trans hec.symm⟩
  have hfL : f ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI f).2 ⟨e, hef, her.trans hfr.symm,
      hec.trans hfc.symm⟩
  have hgL : g ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI g).2 ⟨g', hgg.symm, hg'r.trans hgr.symm,
      hg'c.trans hgc.symm⟩
  have hg'L : g' ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI g').2 ⟨g, hgg, hgr.trans hg'r.symm,
      hgc.trans hg'c.symm⟩
  have heg : e ≠ g := fun h => hww (by rw [← hec, h, hgc])
  have heg' : e ≠ g' := fun h => hww (by rw [← hec, h, hg'c])
  have hfg : f ≠ g := fun h => hww (by rw [← hfc, h, hgc])
  have hfg' : f ≠ g' := fun h => hww (by rw [← hfc, h, hg'c])
  rw [normalizedGap_order_two hU hV hμ _ u w]
  have hTle : ∑ a ∈ (univ : Finset E).filter (fun a => row a = u ∧ col a = w), x a ≤ 1 := by
    rw [← hμ.rowSet_sum u]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha => mem_rowSet.2 (Finset.mem_filter.1 ha).2.1) fun a _ _ => hμ.nonneg_edge a
  have hab : x e + x f ≤
      ∑ a ∈ (univ : Finset E).filter (fun a => row a = u ∧ col a = w), x a := by
    rw [← Finset.sum_pair hef]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hμ.nonneg_edge a
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact he
    · exact hf
  have hT' : ∑ a ∈ (univ : Finset E).filter (fun a => row a = u' ∧ col a = w'), x a =
      ∑ a ∈ (univ : Finset E).filter (fun a => row a = u ∧ col a = w), x a := by
    have hr := bundle_row_split hμ u hww hVa
    have hc := bundle_col_split hμ w' huu hUa
    linarith
  have hab' : x g + x g' ≤
      ∑ a ∈ (univ : Finset E).filter (fun a => row a = u ∧ col a = w), x a := by
    rw [← hT', ← Finset.sum_pair hgg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hμ.nonneg_edge a
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hg
    · exact hg'
  have h5 := five_charges (hμ.nonneg_edge e) (hμ.nonneg_edge f) (hμ.nonneg_edge g)
    (hμ.nonneg_edge g') hab hab' hTle
  have hfour : subdivCharge (x e) + (subdivCharge (x f) +
      (subdivCharge (x g) + subdivCharge (x g'))) ≤
      ∑ ℓ ∈ removableSet row col univ, subdivCharge (x ℓ) := by
    have hs : ∑ ℓ ∈ ({e, f, g, g'} : Finset E), subdivCharge (x ℓ) =
        subdivCharge (x e) + (subdivCharge (x f) +
          (subdivCharge (x g) + subdivCharge (x g'))) := by
      rw [Finset.sum_insert (by simp [hef, heg, heg']), Finset.sum_insert (by simp [hfg, hfg']),
        Finset.sum_pair hgg]
    rw [← hs]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => subdivCharge_nonneg _
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact heL
    · exact hfL
    · exact hgL
    · exact hg'L
  linarith

/-- **Terminal core of order two, sharp bound.**  For a balanced FI core of order two and
minimum occurrence degree at least three, `G_{H,L(H)}(x) ≥ log γ` at every feasible flow. -/
theorem gap_ge_order_two_gamma (hbal : Fintype.card U = Fintype.card V)
    (hU : Fintype.card U = 2) (hFI : CoreFI row col univ)
    (hmin : MinOccDegreeThree row col univ) {x : E → ℝ} {μ : LMatch row col → ℝ}
    (hμ : IsCoreLaw row col x μ) :
    log gammaC ≤ normalizedGap row col (removableSet row col univ) x := by
  have hV : Fintype.card V = 2 := hbal ▸ hU
  obtain ⟨u₁, u₂, hu, huniv⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_univ, hU] : (univ : Finset U).card = 2)
  obtain ⟨w₁, w₂, hw, hwuniv⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_univ, hV] : (univ : Finset V).card = 2)
  have hUa : ∀ a : U, a = u₁ ∨ a = u₂ := fun a => by
    have h := Finset.mem_univ a
    rw [huniv] at h
    simpa using h
  have hVa : ∀ v : V, v = w₁ ∨ v = w₂ := fun v => by
    have h := Finset.mem_univ v
    rw [hwuniv] at h
    simpa using h
  have hUa' : ∀ a : U, a = u₂ ∨ a = u₁ := fun a => (hUa a).symm
  have hVa' : ∀ v : V, v = w₂ ∨ v = w₁ := fun v => (hVa v).symm
  have r1 := bundle_row_card (row := row) (col := col) u₁ hw hVa
  have r2 := bundle_row_card (row := row) (col := col) u₂ hw hVa
  have c1 := bundle_col_card (row := row) (col := col) w₁ hu hUa
  have c2 := bundle_col_card (row := row) (col := col) w₂ hu hUa
  have d1 : 3 ≤ (rowSet row u₁).card := hmin.1 u₁
  have d2 : 3 ≤ (rowSet row u₂).card := hmin.1 u₂
  have d3 : 3 ≤ ((univ : Finset E).filter fun e => col e = w₁).card := hmin.2 w₁
  have d4 : 3 ≤ ((univ : Finset E).filter fun e => col e = w₂).card := hmin.2 w₂
  have hpair :
      (2 ≤ ((univ : Finset E).filter fun e => row e = u₁ ∧ col e = w₁).card ∧
        2 ≤ ((univ : Finset E).filter fun e => row e = u₂ ∧ col e = w₂).card) ∨
      (2 ≤ ((univ : Finset E).filter fun e => row e = u₁ ∧ col e = w₂).card ∧
        2 ≤ ((univ : Finset E).filter fun e => row e = u₂ ∧ col e = w₁).card) := by
    omega
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact gap_ge_of_disjoint_bundles hU hV hFI hμ hu hw hUa hVa h1 h2
  · exact gap_ge_of_disjoint_bundles hU hV hFI hμ hu hw.symm hUa hVa' h1 h2

/-- **Cores without tight cuts, with the star.**  For a balanced FI core `H` of order
`h ≥ 3`, minimum occurrence degree at least three and no nontrivial tight cut,
`G_{H,L(H)}(x) ≥ log (8192/6561) + log (32/27)` at every feasible flow. -/
theorem gap_ge_cutFree_strong (hbal : Fintype.card U = Fintype.card V)
    (hFI : CoreFI row col univ) (hmin : MinOccDegreeThree row col univ)
    (hcut : CutFree row col) (hk : 3 ≤ Fintype.card U) {x : E → ℝ}
    {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) :
    log (8192 / 6561) + log (32 / 27) ≤
      normalizedGap row col (removableSet row col univ) x := by
  obtain ⟨hR, hC, hall⟩ := lavi_lemma_6_1 hbal hFI hcut hk
  obtain ⟨v⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  rw [hall]
  have h52 := (lavi_corollary_5_2 row col v gurvitsCapacityInequality hbal hk hR hC
    ⟨μ, hμ⟩).1
  have hsplit : ∑ ℓ ∈ (univ : Finset E), subdivCharge (x ℓ) =
      ∑ ℓ ∈ rowSet row v, subdivCharge (x ℓ) + ∑ ℓ ∈ offRoot row v, subdivCharge (x ℓ) :=
    (Finset.sum_filter_add_sum_filter_not (univ : Finset E) (fun e => row e = v) _).symm
  have h3 : 3 ≤ (rowSet row v).card := hmin.1 v
  have hstar := log_rowFactor_le_sum_subdivCharge (x := x) (s := rowSet row v) (by omega)
    (fun e _ => hμ.nonneg_edge e) (fun e _ => flow_le_one hμ e) (hμ.rowSet_sum v)
  have hrf : (32 / 27 : ℝ) ≤ rowFactor (rowSet row v).card :=
    calc (32 / 27 : ℝ) = 32 / 27 * 1 := by norm_num
      _ ≤ 32 / 27 * (729 / 512) ^ ((rowSet row v).card - 3) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by norm_num)
      _ ≤ rowFactor (rowSet row v).card := rowFactor_secant h3
  have hlog := Real.log_le_log (by norm_num) hrf
  unfold normalizedGap at h52 ⊢
  rw [hsplit]
  linarith

end Cores

end UniformGap
