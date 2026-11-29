import UniformGap.SecondGap

/-!
# The constant `γ` is attained

The core `H` of order two with bundle multiplicities `(2, 1; 1, 2)` has six occurrences.
Its canonical expansion `D_can(H)` has order six and `14 = 2·6 + 2` positions.  At the flow
`x` with `t₀/2` on the four occurrences of the double bundles and `1 - t₀` on the two single
ones, the normalized gap is exactly `log γ` (`normalizedGap_flow6`).  By Lavi's Lemma 3.1 the
minimum of the permanent on the face of `D_can(H)` is then at most `γ · 2^(-5)`, and by the
second gap it is at least that.  So the minimizer on this face attains the bound
(`second_gap_sharp`).
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- Rows of the six occurrences of the core with multiplicities `(2, 1; 1, 2)`. -/
def row6 : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

/-- Columns of the six occurrences. -/
def col6 : Fin 6 → Fin 2 := ![0, 0, 1, 0, 1, 1]

/-- The extremal flow: `t₀/2` on the double bundles, `1 - t₀` on the single ones. -/
noncomputable def flow6 : Fin 6 → ℝ := ![t0 / 2, t0 / 2, 1 - t0, 1 - t0, t0 / 2, t0 / 2]

theorem flow6_nonneg (e : Fin 6) : 0 ≤ flow6 e := by
  have h0 := t0_pos
  have h1 := one_sub_t0_pos
  fin_cases e <;> simp [flow6] <;> linarith

theorem flow6_row_sum (u : Fin 2) : ∑ e ∈ rowSet row6 u, flow6 e = 1 := by
  unfold rowSet
  rw [Finset.sum_filter, Fin.sum_univ_six]
  fin_cases u <;> simp [row6, flow6]
  ring

theorem flow6_col_sum (w : Fin 2) :
    ∑ e ∈ (univ : Finset (Fin 6)).filter (fun e => col6 e = w), flow6 e = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_six]
  fin_cases w <;> simp [col6, flow6]
  ring

theorem coreAdj6 (u v : Fin 2) : coreAdj row6 col6 univ u v := by
  unfold coreAdj
  revert u v
  decide

theorem coreFI6 : CoreFI row6 col6 univ := by
  refine ⟨fun R hR hlt => ?_, fun u => ?_⟩
  · obtain ⟨u, hu⟩ := hR
    have hN : rowNeighborsOn (coreAdj row6 col6 univ) R = univ :=
      Finset.eq_univ_iff_forall.2 fun v => mem_rowNeighborsOn.2 ⟨u, hu, coreAdj6 u v⟩
    rw [hN, Finset.card_univ]
    exact hlt
  · obtain ⟨e, he, hr, -⟩ := coreAdj6 u 0
    exact ⟨e, he, hr⟩

theorem minOcc6 : MinOccDegreeThree row6 col6 univ := by
  unfold MinOccDegreeThree rowOcc colOcc
  constructor <;> decide

theorem removableSet6 : removableSet row6 col6 univ = {0, 1, 4, 5} := by
  ext e
  rw [mem_removableSet_order_two (by simp) (by simp) coreFI6 e]
  revert e
  decide

/-- `δ(t₀)` and `δ(t₀/2)` in terms of logarithms, and the value of the gap. -/
theorem subdivCharge_t0_add :
    subdivCharge t0 + 4 * subdivCharge (t0 / 2) = log gammaC := by
  have h0 := t0_pos
  have h2 := two_sub_t0_pos
  have e1 : log (t0 / 2) = log t0 - log 2 := log_div h0.ne' two_ne_zero
  have e2 : log (1 - t0 / 2) = log (2 - t0) - log 2 := by
    rw [show (1 - t0 / 2 : ℝ) = (2 - t0) / 2 by ring, log_div h2.ne' two_ne_zero]
  unfold subdivCharge binEntropy
  rw [log_inv, log_inv, log_inv, log_inv, e1, e2, log_gammaC]
  linear_combination t0 * log_t0_rel

/-- The normalized gap of the canonical expansion at the extremal flow is `log γ`. -/
theorem normalizedGap_flow6 {μ : LMatch row6 col6 → ℝ} (hμ : IsCoreLaw row6 col6 flow6 μ) :
    normalizedGap row6 col6 (removableSet row6 col6 univ) flow6 = log gammaC := by
  rw [normalizedGap_order_two (by simp) (by simp) hμ _ 0 0, removableSet6]
  have hT : ∑ e ∈ (univ : Finset (Fin 6)).filter (fun e => row6 e = 0 ∧ col6 e = 0),
      flow6 e = t0 := by
    rw [Finset.sum_filter, Fin.sum_univ_six]
    simp [row6, col6, flow6]
  have hS : ∑ ℓ ∈ ({0, 1, 4, 5} : Finset (Fin 6)), subdivCharge (flow6 ℓ) =
      4 * subdivCharge (t0 / 2) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [flow6]
    ring
  rw [hT, hS]
  exact subdivCharge_t0_add

/-- **The constant `γ` is attained.**  There is a doubly stochastic `6 × 6` matrix whose
support is nearly decomposable, with at least `2·6 + 2 = 14` nonzero entries and permanent
exactly `γ · 2^(1-6)`. -/
theorem second_gap_sharp :
    ∃ A : Square 6, DoublyStochastic A ∧ NearlyDecomposable (support A) ∧
      2 * 6 + 2 ≤ (Finset.univ.filter fun p : Fin 6 × Fin 6 => A p.1 p.2 ≠ 0).card ∧
      permanent A = gammaC * (2 : ℝ) ^ ((1 : ℤ) - ((6 : ℕ) : ℤ)) := by
  have hbal : Fintype.card (Fin 2) = Fintype.card (Fin 2) := rfl
  have hU2 : 2 ≤ Fintype.card (Fin 2) := by simp
  obtain ⟨μ, hμ⟩ := exists_isCoreLaw_of_feasible (row := row6) (col := col6) hbal
    flow6_nonneg flow6_row_sum flow6_col_sum
  have hcR : Fintype.card (Fin 2 ⊕ ↥(removableSet row6 col6 univ)) = 5 + 1 := by
    rw [Fintype.card_sum, Fintype.card_coe, removableSet6]
    rfl
  let eR : Fin (5 + 1) ≃ Fin 2 ⊕ ↥(removableSet row6 col6 univ) :=
    (Fintype.equivFinOfCardEq hcR).symm
  have hND := nearlyDecomposable_expSupport_canonical hbal coreFI6 hU2 eR eR
  have hpos : 2 * (5 + 1) + 2 ≤
      positions (expSupport row6 col6 (removableSet row6 col6 univ) eR eR) :=
    positions_expSupport_ge_of_hubs hbal coreFI6 hU2 eR eR
      (Or.inl ⟨0, 1, by decide, by unfold rowSet; decide, by unfold rowSet; decide⟩)
  have hX := inFace_expandedMatrix row6 col6 eR eR hμ
  obtain ⟨Y, hY⟩ := exists_faceMinimizer ⟨_, hX⟩
  have hlow := gap2At_all (5 + 1) _ hND hpos Y hY.1
  obtain ⟨Z, hZ, -, hlog⟩ := exists_inFace_log_permanent_le_faceFunctional hX
  have h37 := (lavi_eq_3_7 eR eR ⟨μ, hμ⟩).1
  rw [normalizedGap_flow6 hμ] at h37
  have hZpos := permanent_pos_of_doublyStochastic hZ.1
  have hT : foreggerTarget (5 + 1) = ((2 : ℝ) ^ 5)⁻¹ := by
    unfold foreggerTarget
    norm_num
  have hup : permanent Z ≤ gammaC * foreggerTarget (5 + 1) := by
    have hpos' : 0 < gammaC * foreggerTarget (5 + 1) :=
      mul_pos gammaC_pos (foreggerTarget_pos _)
    rw [← Real.log_le_log_iff hZpos hpos', Real.log_mul gammaC_pos.ne'
      (foreggerTarget_pos _).ne', hT, Real.log_inv, Real.log_pow]
    push_cast at h37 ⊢
    linarith
  have hper : permanent Y = gammaC * foreggerTarget (5 + 1) :=
    le_antisymm ((hY.2 Z hZ).trans hup) hlow
  have hsupp := faceMinimizer_support_eq hND hY
  refine ⟨Y, hY.1.1, hsupp ▸ hND, ?_, ?_⟩
  · rw [← positions_support, hsupp]
    exact hpos
  · rw [hper, foreggerTarget_eq_zpow (by norm_num)]

end UniformGap
