import UniformGap.Equality

/-!
# The constant `γ` of the second gap

Let `t₀` be the root in `(0, 1)` of `2t³ - 5t² + 8t - 4`, that is, of `t³ = (1 - t)(2 - t)²`,
and put

  `γ = 2 (1 - t₀) (2 - t₀)⁴ = 1.29283…`.

It is the real root of `16z³ - 317z² + 13056z - 16384` (`gammaC_cubic`).  This file defines
`t₀` (`t0`) and `γ` (`gammaC`), proves the enclosure `1.29282 < γ < 1.29284`, and proves the
estimate behind the second gap (`five_charges`): if `a, b, a', b' ≥ 0`, `a + b ≤ T`,
`a' + b' ≤ T` and `T ≤ 1`, then

  `δ(T) + δ(a) + δ(b) + δ(a') + δ(b') ≥ log γ`.

The proof uses the tangent lines of `δ` at `t₀` (for `T`) and at `t₀/2` (for the other four);
the linear terms cancel because `3 log t₀ = log (1 - t₀) + 2 log (2 - t₀)`.
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- The cubic `2t³ - 5t² + 8t - 4` has a root between `0.741944` and `0.741945`. -/
theorem exists_t0 : ∃ t : ℝ, (741944 / 1000000 : ℝ) < t ∧ t < 741945 / 1000000 ∧
    2 * t ^ 3 - 5 * t ^ 2 + 8 * t - 4 = 0 := by
  have hcont : ContinuousOn (fun t : ℝ => 2 * t ^ 3 - 5 * t ^ 2 + 8 * t - 4)
      (Set.Icc (741944 / 1000000) (741945 / 1000000)) := by fun_prop
  have hle : (741944 / 1000000 : ℝ) ≤ 741945 / 1000000 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc
      ((fun t : ℝ => 2 * t ^ 3 - 5 * t ^ 2 + 8 * t - 4) (741944 / 1000000))
      ((fun t : ℝ => 2 * t ^ 3 - 5 * t ^ 2 + 8 * t - 4) (741945 / 1000000)) := by
    constructor <;> norm_num
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hle hcont h0
  have hft' : 2 * t ^ 3 - 5 * t ^ 2 + 8 * t - 4 = 0 := hft
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_, hft'⟩
  · rintro rfl
    norm_num at hft'
  · rintro rfl
    norm_num at hft'

/-- The number `t₀ = 0.74194…`: the root of `2t³ - 5t² + 8t - 4` in `(0.741944, 0.741945)`. -/
noncomputable def t0 : ℝ := Classical.choose exists_t0

theorem t0_gt : (741944 / 1000000 : ℝ) < t0 := (Classical.choose_spec exists_t0).1

theorem t0_lt : t0 < 741945 / 1000000 := (Classical.choose_spec exists_t0).2.1

theorem t0_cubic : 2 * t0 ^ 3 - 5 * t0 ^ 2 + 8 * t0 - 4 = 0 :=
  (Classical.choose_spec exists_t0).2.2

theorem t0_pos : 0 < t0 := by linarith [t0_gt]

theorem one_sub_t0_pos : 0 < 1 - t0 := by linarith [t0_lt]

theorem two_sub_t0_pos : 0 < 2 - t0 := by linarith [t0_lt]

/-- `t₀³ = (1 - t₀)(2 - t₀)²`. -/
theorem t0_rel : t0 ^ 3 = (1 - t0) * (2 - t0) ^ 2 := by
  linear_combination (1 / 2 : ℝ) * t0_cubic + (1 / 2 : ℝ) * t0_cubic

/-- `3 log t₀ = log (1 - t₀) + 2 log (2 - t₀)`. -/
theorem log_t0_rel : 3 * log t0 = log (1 - t0) + 2 * log (2 - t0) := by
  have h := congrArg log t0_rel
  rw [log_pow, log_mul one_sub_t0_pos.ne' (pow_pos two_sub_t0_pos 2).ne', log_pow] at h
  push_cast at h
  linarith

/-- The constant of the second gap, `γ = 2 (1 - t₀) (2 - t₀)⁴ = 1.29283…`. -/
noncomputable def gammaC : ℝ := 2 * (1 - t0) * (2 - t0) ^ 4

theorem gammaC_pos : 0 < gammaC :=
  mul_pos (mul_pos two_pos one_sub_t0_pos) (pow_pos two_sub_t0_pos 4)

/-- `log γ = log 2 + log (1 - t₀) + 4 log (2 - t₀)`. -/
theorem log_gammaC : log gammaC = log 2 + log (1 - t0) + 4 * log (2 - t0) := by
  unfold gammaC
  rw [log_mul (mul_pos two_pos one_sub_t0_pos).ne' (pow_pos two_sub_t0_pos 4).ne',
    log_mul two_ne_zero one_sub_t0_pos.ne', log_pow]
  push_cast
  ring

/-- `γ` is a root of `16z³ - 317z² + 13056z - 16384`. -/
theorem gammaC_cubic :
    16 * gammaC ^ 3 - 317 * gammaC ^ 2 + 13056 * gammaC - 16384 = 0 := by
  unfold gammaC
  linear_combination (-64 * t0 ^ 12 + 1568 * t0 ^ 11 - 17520 * t0 ^ 10 + 117800 * t0 ^ 9 -
    529308 * t0 ^ 8 + 1667328 * t0 ^ 7 - 3751468 * t0 ^ 6 + 6016576 * t0 ^ 5 -
    6732240 * t0 ^ 4 + 5039104 * t0 ^ 3 - 2383424 * t0 ^ 2 + 705536 * t0 - 150272) * t0_cubic

/-- `γ < 1.29284`. -/
theorem gammaC_lt : gammaC < 129284 / 100000 := by
  have h1 : 1 - t0 < 258056 / 1000000 := by linarith [t0_gt]
  have h2 : 2 - t0 < 1258056 / 1000000 := by linarith [t0_gt]
  have h4 : (2 - t0) ^ 4 < (1258056 / 1000000 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ h2 two_sub_t0_pos.le (by norm_num)
  have hmul := mul_lt_mul'' h1 h4 one_sub_t0_pos.le (pow_nonneg two_sub_t0_pos.le 4)
  have hnum : (2 : ℝ) * (258056 / 1000000 * (1258056 / 1000000) ^ 4) < 129284 / 100000 := by
    norm_num
  have heq : gammaC = 2 * ((1 - t0) * (2 - t0) ^ 4) := by
    unfold gammaC
    ring
  rw [heq]
  linarith

/-- `1.29282 < γ`. -/
theorem gammaC_gt : (129282 / 100000 : ℝ) < gammaC := by
  have h1 : (258055 / 1000000 : ℝ) < 1 - t0 := by linarith [t0_lt]
  have h2 : (1258055 / 1000000 : ℝ) < 2 - t0 := by linarith [t0_lt]
  have h4 : (1258055 / 1000000 : ℝ) ^ 4 < (2 - t0) ^ 4 :=
    pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
  have hmul := mul_lt_mul'' h1 h4 (by norm_num) (by positivity)
  have hnum : (129282 / 100000 : ℝ) < 2 * (258055 / 1000000 * (1258055 / 1000000) ^ 4) := by
    norm_num
  have heq : gammaC = 2 * ((1 - t0) * (2 - t0) ^ 4) := by
    unfold gammaC
    ring
  rw [heq]
  linarith

/-- `log (32/27) ≤ log γ`. -/
theorem log_32_27_le_log_gammaC : log (32 / 27 : ℝ) ≤ log gammaC :=
  Real.log_le_log (by norm_num) (by linarith [gammaC_gt])

/-- `log γ ≤ log (27/16)`. -/
theorem log_gammaC_le_log_27_16 : log gammaC ≤ log (27 / 16 : ℝ) :=
  Real.log_le_log gammaC_pos (by linarith [gammaC_lt])

/-- `log γ ≤ log (8192/6561) + log (32/27)`. -/
theorem log_gammaC_le_add : log gammaC ≤ log (8192 / 6561 : ℝ) + log (32 / 27) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  refine Real.log_le_log gammaC_pos ?_
  have h : (129284 / 100000 : ℝ) ≤ 8192 / 6561 * (32 / 27) := by norm_num
  linarith [gammaC_lt]

/-- **Five charges.**  If `a, b, a', b' ≥ 0`, `a + b ≤ T`, `a' + b' ≤ T` and `T ≤ 1`, then
`δ(T) + δ(a) + δ(b) + δ(a') + δ(b') ≥ log γ`.  Equality holds at `T = t₀`,
`a = b = a' = b' = t₀/2`. -/
theorem five_charges {T a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hab : a + b ≤ T) (hab' : a' + b' ≤ T) (hT : T ≤ 1) :
    log gammaC ≤ subdivCharge T + (subdivCharge a + subdivCharge b) +
      (subdivCharge a' + subdivCharge b') := by
  have h0 := t0_pos
  have h1 := one_sub_t0_pos
  have h2 := two_sub_t0_pos
  have hT0 : 0 ≤ T := by linarith
  have hT1 := tangent_le_subdivCharge (y := T) (y₀ := t0) hT0 hT h0 (by linarith)
  have htan : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      log (2 - t0) + y * (log t0 - log (2 - t0)) ≤ subdivCharge y := by
    intro y hy0 hy1
    have h := tangent_le_subdivCharge (y := y) (y₀ := t0 / 2) hy0 hy1 (by linarith)
      (by linarith)
    have e1 : log (t0 / 2) = log t0 - log 2 := log_div h0.ne' two_ne_zero
    have e2 : log (1 - t0 / 2) = log (2 - t0) - log 2 := by
      rw [show (1 - t0 / 2 : ℝ) = (2 - t0) / 2 by ring, log_div h2.ne' two_ne_zero]
    rw [e1, e2] at h
    linarith
  have t1 := htan a ha (by linarith)
  have t2 := htan b hb (by linarith)
  have t3 := htan a' ha' (by linarith)
  have t4 := htan b' hb' (by linarith)
  have hneg : log t0 ≤ log (2 - t0) := Real.log_le_log h0 (by linarith [t0_lt])
  have hprod := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * T - (a + b + a' + b'))
    (sub_nonneg.2 hneg)
  have hTrel : T * (3 * log t0) = T * (log (1 - t0) + 2 * log (2 - t0)) := by
    rw [log_t0_rel]
  rw [log_gammaC]
  linarith

end UniformGap
