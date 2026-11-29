import UniformGap.Main

/-!
# Equality in the terminal branch

At a positive flow `x` of a terminal core, `G_{H,L(H)}(x) ≥ log (32/27)`
(`terminal_gap_ge`).  This file determines when equality holds:

  the core has order one and exactly three occurrences, and `x_e = 1/3` for each of them

(`terminal_gap_eq`).  The four cases:

* order one: `G = ∑ δ(x_e)`, and the tangent line of `δ` at `1/3` gives
  `∑ δ(x_e) ≥ q log (4/3) - log 2` with equality only if every `x_e = 1/3`; the right-hand
  side exceeds `log (32/27) = 3 log (4/3) - log 2` when `q ≥ 4` (`order_one_eq`);
* order two: strict.  Besides the parallel pair used for the bound, a second bundle carries
  two parallel occurrences `g, g'`, whose flows cannot both be `1/2`, because a third
  occurrence at their column has positive flow (`gap_gt_order_two`);
* order at least three without a nontrivial tight cut: strict, since
  `log (8192/6561) > log (32/27)`;
* order at least three with a nontrivial tight cut: strict (`gap_gt_tightCut`).
-/

namespace UniformGap

open LaviSection2 Finset Real

private theorem mul_log_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * log b ≤ a * log a + (b - a) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, zero_add, sub_zero]
    exact hb.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hb h)
    rw [Real.log_div hb.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have e : a * (b / a - 1) = b - a := by field_simp
    rw [e] at h2
    linarith

private theorem mul_log_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    a * log b < a * log a + (b - a) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, zero_add, sub_zero]
    exact hb
  · have hne : b / a ≠ 1 := fun hx => hab ((div_eq_one_iff_eq h.ne').1 hx).symm
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hb h) hne
    rw [Real.log_div hb.ne' h.ne'] at h1
    have h2 := mul_lt_mul_of_pos_left h1 h
    have e : a * (b / a - 1) = b - a := by field_simp
    rw [e] at h2
    linarith

/-- **Tangent lines of the subdivision charge, strict form.**  For `0 ≤ y ≤ 1`,
`0 < y₀ < 1` and `y ≠ y₀`, `δ(y) > log 2 + y log y₀ + (1 - y) log (1 - y₀)`. -/
theorem tangent_lt_subdivCharge {y y₀ : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (h0 : 0 < y₀)
    (h1 : y₀ < 1) (hne : y ≠ y₀) :
    log 2 + y * log y₀ + (1 - y) * log (1 - y₀) < subdivCharge y := by
  have k1 := mul_log_lt hy0 h0 hne
  have k2 := mul_log_le (sub_nonneg.2 hy1) (sub_pos.2 h1)
  unfold subdivCharge binEntropy
  rw [log_inv, log_inv]
  linarith

/-- The tangent line of `δ` at `1/3`: `δ(y) ≥ (2 log 2 - log 3) - y log 2` for `0 ≤ y ≤ 1`. -/
theorem tangent_third_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    2 * log 2 - log 3 - y * log 2 ≤ subdivCharge y := by
  have h := tangent_le_subdivCharge (y := y) (y₀ := 1 / 3) hy0 hy1 (by norm_num) (by norm_num)
  have e3 : log (1 / 3 : ℝ) = -log 3 := by rw [one_div, log_inv]
  have e4 : log (1 - 1 / 3 : ℝ) = log 2 - log 3 := by
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num]
    exact log_div (by norm_num) (by norm_num)
  rw [e3, e4] at h
  linarith

/-- Strict form of `tangent_third_le` away from `1/3`. -/
theorem tangent_third_lt {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hne : y ≠ 1 / 3) :
    2 * log 2 - log 3 - y * log 2 < subdivCharge y := by
  have h := tangent_lt_subdivCharge (y := y) (y₀ := 1 / 3) hy0 hy1 (by norm_num) (by norm_num)
    hne
  have e3 : log (1 / 3 : ℝ) = -log 3 := by rw [one_div, log_inv]
  have e4 : log (1 - 1 / 3 : ℝ) = log 2 - log 3 := by
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num]
    exact log_div (by norm_num) (by norm_num)
  rw [e3, e4] at h
  linarith

/-- `0 < 2 log 2 - log 3`, that is, `log (4/3) > 0`. -/
theorem two_log_two_sub_log_three_pos : 0 < 2 * log 2 - log 3 := by
  have h34 : log (3 : ℝ) < log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  linarith

section Cores

variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
  [DecidableEq U] [DecidableEq V] [DecidableEq E] {row : E → U} {col : E → V}

/-- **Equality for a terminal core of order one.**  If the normalized gap of a balanced core
of order one and minimum occurrence degree at least three is at most `log (32/27)` at a
feasible flow `x`, then the core has exactly three occurrences and `x_e = 1/3` for each. -/
theorem order_one_eq (hbal : Fintype.card U = Fintype.card V) (hU : Fintype.card U = 1)
    (hmin : MinOccDegreeThree row col univ) {x : E → ℝ} {μ : LMatch row col → ℝ}
    (hμ : IsCoreLaw row col x μ)
    (hle : normalizedGap row col (removableSet row col univ) x ≤ log (32 / 27)) :
    Fintype.card E = 3 ∧ ∀ e, x e = 1 / 3 := by
  obtain ⟨u⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  have hq : 3 ≤ Fintype.card E := (hmin.1 u).trans (Finset.card_le_univ _)
  obtain ⟨h1, -, -, -⟩ := lavi_eq_7_2 hbal hU hq hμ
  rw [h1, log_32_27] at hle
  have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.1 hU.le
  have huniv : rowSet row u = univ :=
    eq_univ_iff_forall.2 fun e => mem_rowSet.2 (Subsingleton.elim _ _)
  have hsum : ∑ e, x e = 1 := huniv ▸ hμ.rowSet_sum u
  have hx0 : ∀ e, 0 ≤ x e := hμ.nonneg_edge
  have hx1 : ∀ e, x e ≤ 1 := fun e => by
    rw [← hsum]
    exact Finset.single_le_sum (fun e _ => hx0 e) (mem_univ e)
  have hc₀ := two_log_two_sub_log_three_pos
  have hlin : ∑ e, (2 * log 2 - log 3 - x e * log 2) =
      (Fintype.card E : ℝ) * (2 * log 2 - log 3) - log 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul, hsum, one_mul]
  have hlow : (Fintype.card E : ℝ) * (2 * log 2 - log 3) - log 2 ≤
      ∑ e, subdivCharge (x e) := by
    rw [← hlin]
    exact Finset.sum_le_sum fun e _ => tangent_third_le (hx0 e) (hx1 e)
  have hq3 : Fintype.card E = 3 := by
    have h : (Fintype.card E : ℝ) * (2 * log 2 - log 3) ≤ 3 * (2 * log 2 - log 3) := by
      linarith
    have h' : (Fintype.card E : ℝ) ≤ 3 := le_of_mul_le_mul_right h hc₀
    have h'' : Fintype.card E ≤ 3 := by exact_mod_cast h'
    omega
  refine ⟨hq3, fun e₀ => ?_⟩
  by_contra hne
  have hlt : ∑ e, (2 * log 2 - log 3 - x e * log 2) < ∑ e, subdivCharge (x e) :=
    Finset.sum_lt_sum (fun e _ => tangent_third_le (hx0 e) (hx1 e))
      ⟨e₀, mem_univ _, tangent_third_lt (hx0 e₀) (hx1 e₀) hne⟩
  rw [hlin, hq3] at hlt
  push_cast at hlt
  linarith

/-- **A terminal core of order two is strict.**  For a balanced FI core of order two and
minimum occurrence degree at least three, `G_{H,L(H)}(x) > log (32/27)` at every positive
feasible flow. -/
theorem gap_gt_order_two (hbal : Fintype.card U = Fintype.card V) (hU : Fintype.card U = 2)
    (hFI : CoreFI row col univ) (hmin : MinOccDegreeThree row col univ) {x : E → ℝ}
    {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) (hpos : ∀ e, 0 < x e) :
    log (32 / 27) < normalizedGap row col (removableSet row col univ) x := by
  have hV : Fintype.card V = 2 := hbal ▸ hU
  obtain ⟨u⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  -- a parallel pair `e, f` at the row `u`
  obtain ⟨e, he, f, hf, hef, hcol⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := rowSet row u) (t := (univ : Finset V))
      (f := col) (by rw [Finset.card_univ, hV]; exact hmin.1 u) (fun a _ => mem_univ _)
  have hrow : row f = row e := (mem_rowSet.1 hf).trans (mem_rowSet.1 he).symm
  have heL : e ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI e).2 ⟨f, hef.symm, hrow, hcol.symm⟩
  have hfL : f ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI f).2 ⟨e, hef, hrow.symm, hcol⟩
  -- the other column `w'`
  obtain ⟨w', hw'⟩ : ∃ w', w' ≠ col e := by
    by_contra h
    push Not at h
    have hle : Fintype.card V ≤ 1 :=
      Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
    omega
  -- a parallel pair `g, g'` at the column `w'`
  obtain ⟨g, hg, g', hg', hgg, hrowg⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (univ : Finset E).filter fun a => col a = w') (t := (univ : Finset U))
      (f := row) (by rw [Finset.card_univ, hU]; exact hmin.2 w') (fun a _ => mem_univ _)
  have hgc : col g = w' := (Finset.mem_filter.1 hg).2
  have hg'c : col g' = w' := (Finset.mem_filter.1 hg').2
  have hgL : g ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI g).2 ⟨g', hgg.symm, hrowg.symm, hg'c.trans hgc.symm⟩
  have hg'L : g' ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI g').2 ⟨g, hgg, hrowg, hgc.trans hg'c.symm⟩
  have hfc : col f = col e := hcol.symm
  have heg : e ≠ g := fun h => hw' (by rw [← hgc, ← h])
  have heg' : e ≠ g' := fun h => hw' (by rw [← hg'c, ← h])
  have hfg : f ≠ g := fun h => hw' (by rw [← hgc, ← h, hfc])
  have hfg' : f ≠ g' := fun h => hw' (by rw [← hg'c, ← h, hfc])
  -- a third occurrence `k` at the column `w'`, from the other row
  obtain ⟨u'', hu''⟩ : ∃ u'', u'' ≠ row g := by
    by_contra h
    push Not at h
    have hle : Fintype.card U ≤ 1 :=
      Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
    omega
  obtain ⟨k, hkrow, hkcol⟩ : ∃ k, row k = u'' ∧ col k = w' := by
    have h := hFI.1 {u''} (Finset.singleton_nonempty _)
      (by rw [Finset.card_singleton, hU]; norm_num)
    rw [Finset.card_singleton] at h
    have hN : rowNeighborsOn (coreAdj row col univ) {u''} = univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hle := Finset.card_le_univ (rowNeighborsOn (coreAdj row col univ) {u''})
      omega
    have hw : w' ∈ rowNeighborsOn (coreAdj row col univ) {u''} := hN ▸ mem_univ w'
    obtain ⟨i, hi, k, -, hkr, hkc⟩ := mem_rowNeighborsOn.1 hw
    rw [Finset.mem_singleton] at hi
    exact ⟨k, hkr.trans hi, hkc⟩
  have hkg : k ≠ g := fun h => hu'' (by rw [← hkrow, h])
  have hkg' : k ≠ g' := fun h => hu'' (by rw [← hkrow, h, hrowg])
  have h3 : x k + (x g + x g') ≤ 1 := by
    rw [← hμ.colSet_sum w']
    have hsub : ({k, g, g'} : Finset E) ⊆ (univ : Finset E).filter fun a => col a = w' := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨mem_univ _, hkcol⟩
      · exact hg
      · exact hg'
    have hs : ∑ a ∈ ({k, g, g'} : Finset E), x a = x k + (x g + x g') := by
      rw [Finset.sum_insert (by simp [hkg, hkg']), Finset.sum_pair hgg]
    rw [← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hμ.nonneg_edge a
  have hk := hpos k
  have hδ : 0 < subdivCharge (x g) + subdivCharge (x g') := by
    by_cases h : x g = 1 / 2
    · have h' : x g' ≠ 1 / 2 := fun h' => by linarith
      linarith [subdivCharge_pos h', subdivCharge_nonneg (x g)]
    · linarith [subdivCharge_pos h, subdivCharge_nonneg (x g')]
  -- the gap
  rw [normalizedGap_order_two hU hV hμ _ (row e) (col e)]
  set B : Finset E := (univ : Finset E).filter fun e' => row e' = row e ∧ col e' = col e
  have hsubB : ({e, f} : Finset E) ⊆ B :=
    Finset.insert_subset_iff.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, rfl, rfl⟩,
      Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨mem_univ _, hrow, hfc⟩)⟩
  have hge : x e + x f ≤ ∑ e' ∈ B, x e' := by
    rw [← Finset.sum_pair hef]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubB fun a _ _ => hμ.nonneg_edge a
  have hle : ∑ e' ∈ B, x e' ≤ 1 := by
    rw [← hμ.rowSet_sum (row e)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha => mem_rowSet.2 (Finset.mem_filter.1 ha).2.1) fun a _ _ => hμ.nonneg_edge a
  have h3c := three_charges (hμ.nonneg_edge e) (hμ.nonneg_edge f) hge hle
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

/-- **Equality in the terminal branch, at the core level.**  Let `H` be a balanced FI core of
order `h ≥ 1` and minimum occurrence degree at least three, `x` a positive feasible flow,
and assume the gap bound below order `h + |L(H)|`.  If `G_{H,L(H)}(x) ≤ log (32/27)`, then
`H` has order one and exactly three occurrences, and `x_e = 1/3` for each of them. -/
theorem terminal_gap_eq (hbal : Fintype.card U = Fintype.card V) (hU : 1 ≤ Fintype.card U)
    (hFI : CoreFI row col univ) (hmin : MinOccDegreeThree row col univ)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) (hpos : ∀ e, 0 < x e)
    (hIH : GapBelow (Fintype.card U + (removableSet row col univ).card))
    (hle : normalizedGap row col (removableSet row col univ) x ≤ log (32 / 27)) :
    Fintype.card U = 1 ∧ Fintype.card E = 3 ∧ ∀ e, x e = 1 / 3 := by
  rcases Nat.lt_or_ge (Fintype.card U) 3 with hlt | hk
  · rcases Nat.lt_or_ge (Fintype.card U) 2 with h1 | h2
    · have hU1 : Fintype.card U = 1 := by omega
      exact ⟨hU1, order_one_eq hbal hU1 hmin hμ hle⟩
    · exact absurd hle (not_le.2 (gap_gt_order_two hbal (by omega) hFI hmin hμ hpos))
  · exfalso
    have hstrict : log (32 / 27 : ℝ) < log (8192 / 6561) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    by_cases hcut : CutFree row col
    · have := gap_ge_cutFree gurvitsCapacityInequality hbal hFI hcut hk ⟨μ, hμ⟩
      linarith
    · have hex : ∃ R C, IsNontrivialShore row col R C := by
        by_contra h
        exact hcut fun R C hRC => h ⟨R, C, hRC⟩
      have := gap_gt_tightCut hbal hFI hmin hex hμ hpos hIH
      linarith

end Cores

end UniformGap
