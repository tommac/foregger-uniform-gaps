import LaviSection2.LaviTheorem11Unconditional

/-!
# Three subdivision charges, and the terminal cores of order one and two

Lavi's subdivision charge is `δ(t) = log 2 - h₂(t)` (`LaviSection2.subdivCharge`), with `h₂`
the binary entropy.  This file proves the one new analytic fact used by the gap theorem,

  `δ(T) + δ(a) + δ(b) ≥ log (32/27)`  whenever  `a, b ≥ 0` and `a + b ≤ T ≤ 1`

(`three_charges`), and derives from it the bound `G ≥ log (32/27)` for the normalized gap
of a terminal core of order two (`gap_ge_order_two`).  For a core of order one the same
bound is Lavi's (7.2) (`gap_ge_order_one`).

The proof of `three_charges` uses only `log x ≤ x - 1`: for `0 ≤ y ≤ 1` and `0 < y₀ < 1`,

  `δ(y) ≥ log 2 + y log y₀ + (1 - y) log (1 - y₀)`

(`tangent_le_subdivCharge`; the right-hand side is the tangent line of `δ` at `y₀`).  Take
`y₀ = 2/3` for `T` and `y₀ = 1/3` for `a` and `b`, and add:

  `δ(T) + δ(a) + δ(b) ≥ 5 log 2 - 3 log 3 + (T - a - b) log 2 ≥ log (32/27)`.
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- **Tangent lines of the subdivision charge.**  For `0 ≤ y ≤ 1` and `0 < y₀ < 1`,
`δ(y) ≥ log 2 + y log y₀ + (1 - y) log (1 - y₀)`.  Equivalently, the relative entropy of
`(y, 1 - y)` with respect to `(y₀, 1 - y₀)` is nonnegative. -/
theorem tangent_le_subdivCharge {y y₀ : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (h0 : 0 < y₀)
    (h1 : y₀ < 1) : log 2 + y * log y₀ + (1 - y) * log (1 - y₀) ≤ subdivCharge y := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → a * log b ≤ a * log a + (b - a) := by
    intro a b ha hb
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul, zero_add, sub_zero]
      exact hb.le
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hb h)
      rw [Real.log_div hb.ne' h.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have e : a * (b / a - 1) = b - a := by field_simp
      rw [e] at h2
      linarith
  have k1 := key hy0 h0
  have k2 := key (sub_nonneg.2 hy1) (sub_pos.2 h1)
  unfold subdivCharge binEntropy
  rw [log_inv, log_inv]
  linarith

/-- `log (32/27) = 5 log 2 - 3 log 3`. -/
theorem log_32_27 : log (32 / 27) = 5 * log 2 - 3 * log 3 := by
  have h32 : (32 : ℝ) = 2 ^ 5 := by norm_num
  have h27 : (27 : ℝ) = 3 ^ 3 := by norm_num
  rw [log_div (by norm_num) (by norm_num), h32, h27, log_pow, log_pow]
  push_cast
  ring

/-- **Three charges.**  If `a, b ≥ 0` and `a + b ≤ T ≤ 1`, then
`δ(T) + δ(a) + δ(b) ≥ log (32/27)`.  Equality holds at `T = 2/3`, `a = b = 1/3`. -/
theorem three_charges {T a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ T) (hT : T ≤ 1) :
    log (32 / 27) ≤ subdivCharge T + subdivCharge a + subdivCharge b := by
  have h1 := tangent_le_subdivCharge (y := T) (y₀ := 2 / 3) (by linarith) hT (by norm_num)
    (by norm_num)
  have h2 := tangent_le_subdivCharge (y := a) (y₀ := 1 / 3) ha (by linarith) (by norm_num)
    (by norm_num)
  have h3 := tangent_le_subdivCharge (y := b) (y₀ := 1 / 3) hb (by linarith) (by norm_num)
    (by norm_num)
  have e1 : log (2 / 3 : ℝ) = log 2 - log 3 := log_div (by norm_num) (by norm_num)
  have e2 : log (1 - 2 / 3 : ℝ) = -log 3 := by
    rw [show (1 - 2 / 3 : ℝ) = 3⁻¹ by norm_num, log_inv]
  have e3 : log (1 / 3 : ℝ) = -log 3 := by rw [one_div, log_inv]
  have e4 : log (1 - 1 / 3 : ℝ) = log 2 - log 3 := by
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num]
    exact e1
  rw [e1, e2] at h1
  rw [e3, e4] at h2 h3
  rw [log_32_27]
  have hl2 : (0 : ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have hprod := mul_nonneg (sub_nonneg.2 hab) hl2
  linarith

/-- `log (32/27) ≤ log (8192/6561)`. -/
theorem log_32_27_le : log (32 / 27 : ℝ) ≤ log (8192 / 6561) :=
  Real.log_le_log (by norm_num) (by norm_num)

/-- `0 < log (32/27)`. -/
theorem log_32_27_pos : 0 < log (32 / 27 : ℝ) := Real.log_pos (by norm_num)

section Cores

variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
  [DecidableEq U] [DecidableEq V] [DecidableEq E] {row : E → U} {col : E → V}

/-- **Terminal core of order one.**  For a balanced core of order one and minimum occurrence
degree at least three, `G_{H,L(H)}(x) ≥ log (32/27)` at every feasible flow.  This is Lavi's
(7.2) with `q ≥ 3`: `G ≥ log A_q` and `A_q ≥ A_3 = 32/27`. -/
theorem gap_ge_order_one (hbal : Fintype.card U = Fintype.card V) (hU : Fintype.card U = 1)
    (hmin : MinOccDegreeThree row col univ) {x : E → ℝ} {μ : LMatch row col → ℝ}
    (hμ : IsCoreLaw row col x μ) :
    log (32 / 27) ≤ normalizedGap row col (removableSet row col univ) x := by
  obtain ⟨u⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  have hq : 3 ≤ Fintype.card E := (hmin.1 u).trans (Finset.card_le_univ _)
  obtain ⟨h1, h2, h3, -⟩ := lavi_eq_7_2 hbal hU hq hμ
  have hrf : (32 / 27 : ℝ) ≤ rowFactor (Fintype.card E) :=
    calc (32 / 27 : ℝ) = 32 / 27 * 1 := by norm_num
      _ ≤ 32 / 27 * (729 / 512) ^ (Fintype.card E - 3) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by norm_num)
      _ ≤ rowFactor (Fintype.card E) := rowFactor_secant hq
  have hlog := Real.log_le_log (by norm_num) hrf
  rw [h1]
  linarith

/-- In a core of order two, two parallel long occurrences force
`G_{H,L}(x) ≥ log (32/27)` at every feasible flow.  By Lavi's (6.4) without a marker,
`G = δ(t) + ∑_{ℓ ∈ L} δ(x_ℓ)` with `t` the flow of the bundle of the pair; the two flows
`x_e`, `x_f` of the pair satisfy `x_e + x_f ≤ t ≤ 1`, and `three_charges` applies. -/
theorem normalizedGap_ge_order_two (hU : Fintype.card U = 2) (hV : Fintype.card V = 2)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) {L : Finset E}
    {e f : E} (he : e ∈ L) (hf : f ∈ L) (hef : e ≠ f) (hrow : row f = row e)
    (hcol : col f = col e) : log (32 / 27) ≤ normalizedGap row col L x := by
  rw [normalizedGap_order_two hU hV hμ L (row e) (col e)]
  set B : Finset E := (univ : Finset E).filter fun e' => row e' = row e ∧ col e' = col e
  have hsub : ({e, f} : Finset E) ⊆ B :=
    Finset.insert_subset_iff.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, rfl, rfl⟩,
      Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨mem_univ _, hrow, hcol⟩)⟩
  have hge : x e + x f ≤ ∑ e' ∈ B, x e' := by
    rw [← Finset.sum_pair hef]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => hμ.nonneg_edge g
  have hle : ∑ e' ∈ B, x e' ≤ 1 := by
    rw [← hμ.rowSet_sum (row e)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun g hg => mem_rowSet.2 (Finset.mem_filter.1 hg).2.1) fun g _ _ => hμ.nonneg_edge g
  have h3 := three_charges (hμ.nonneg_edge e) (hμ.nonneg_edge f) hge hle
  have hpair : subdivCharge (x e) + subdivCharge (x f) ≤ ∑ ℓ ∈ L, subdivCharge (x ℓ) := by
    rw [← Finset.sum_pair (f := fun ℓ => subdivCharge (x ℓ)) hef]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset_iff.2 ⟨he, Finset.singleton_subset_iff.2 hf⟩)
      fun g _ _ => subdivCharge_nonneg _
  linarith

/-- **Terminal core of order two.**  For a balanced FI core of order two and minimum
occurrence degree at least three, `G_{H,L(H)}(x) ≥ log (32/27)` at every feasible flow: a
row with three occurrences and two columns carries two parallel occurrences, which are
removable, hence long in `D_can(H)`. -/
theorem gap_ge_order_two (hbal : Fintype.card U = Fintype.card V) (hU : Fintype.card U = 2)
    (hFI : CoreFI row col univ) (hmin : MinOccDegreeThree row col univ) {x : E → ℝ}
    {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) :
    log (32 / 27) ≤ normalizedGap row col (removableSet row col univ) x := by
  have hV : Fintype.card V = 2 := hbal ▸ hU
  obtain ⟨u⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e, he, f, hf, hef, hcol⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := rowSet row u) (t := (univ : Finset V))
      (f := col) (by rw [Finset.card_univ, hV]; exact hmin.1 u) (fun a _ => mem_univ _)
  have hrow : row f = row e := (mem_rowSet.1 hf).trans (mem_rowSet.1 he).symm
  have heL : e ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI e).2 ⟨f, hef.symm, hrow, hcol.symm⟩
  have hfL : f ∈ removableSet row col univ :=
    (mem_removableSet_order_two hU hV hFI f).2 ⟨e, hef, hrow.symm, hcol⟩
  exact normalizedGap_ge_order_two hU hV hμ heL hfL hef hrow hcol.symm

/-- **A whole-face bound with a constant gives the gap** (Lavi's Lemma 3.1 and (3.7)).  If
every doubly stochastic matrix on the expansion `D(H, L)`, of order `n ≥ 1`, has permanent at
least `c · 2^(1-n)`, then `G_{H,L}(x) ≥ log c` at every feasible flow `x` of `H`.  With
`c = 1` this is `LaviSection2.gap_nonneg_of_face_bound`. -/
theorem gap_ge_of_face_bound {n : ℕ} (L : Finset E) (eR : Fin n ≃ U ⊕ ↥L)
    (eC : Fin n ≃ V ⊕ ↥L) {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ)
    (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ A : Square n, InFace (expSupport row col L eR eC) A →
      c * foreggerTarget n ≤ permanent A) :
    log c ≤ normalizedGap row col L x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h37, -⟩ := lavi_eq_3_7 eR eC ⟨μ, hμ⟩
  obtain ⟨Z, hZ, -, hlog⟩ :=
    exists_inFace_log_permanent_le_faceFunctional (inFace_expandedMatrix row col eR eC hμ)
  have hT : 0 < foreggerTarget (m + 1) := foreggerTarget_pos _
  have hZb : log (c * foreggerTarget (m + 1)) ≤ log (permanent Z) :=
    Real.log_le_log (mul_pos hc hT) (hbound Z hZ)
  rw [Real.log_mul hc.ne' hT.ne', log_foreggerTarget (by omega)] at hZb
  rw [h37]
  push_cast at hZb ⊢
  linarith

end Cores

end UniformGap
