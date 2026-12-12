import Haldane.Basic

/-!
# Elementary constants for the tail invariant

The bounds use rational comparisons after taking integer powers. The only
numerical estimate imported from Mathlib is its proved enclosure of `exp 1`.
-/

namespace Haldane

private theorem exp_one_upper : Real.exp 1 < 2.7183 :=
  Real.exp_one_lt_d9.trans (by norm_num)

private theorem exp_one_lower : 2.71 < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

/-- Clearing the denominator of 3.4 reduces the comparison to powers 17 and 5. -/
theorem log30_lower : 3.4 < Real.log 30 := by
  have h : Real.exp 1 ^ 17 < (30 : ℝ) ^ 5 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le exp_one_upper.le 17) (by norm_num)
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at hl
  norm_num at hl
  linarith

theorem log30_upper : Real.log 30 < 3.5 := by
  have h : (30 : ℝ) ^ 2 < Real.exp 1 ^ 7 :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_lower.le 7)
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at hl
  norm_num at hl
  linarith

theorem logr_lower {q : ℝ} (hq : 0 < q) (hQ : q ≤ 0.1) : 3.4 < Real.log (3 / q) :=
  log30_lower.trans_le (Real.log_le_log (by norm_num) ((le_div_iff₀ hq).2 (by linarith)))

/-- The tangent bound for log at 1 replaces a separate monotonicity argument. -/
theorem qr_upper {q : ℝ} (hq : 0 < q) (hQ : q ≤ 0.1) : q * Real.log (3 / q) ≤ 0.35 := by
  rw [show 3 / q = 30 * (0.1 / q) by ring, Real.log_mul (by norm_num) (by positivity)]
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 0.1 / q by positivity)) hq.le
  rw [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one] at h
  linarith [mul_lt_mul_of_pos_left log30_upper hq]

/-- For the fractional part, the geometric series is already sharp enough. -/
theorem log3000_lower : 8.004 < Real.log 3000 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num),
    show (8.004 : ℝ) = ↑(8 : ℕ) * (1 : ℝ) + 0.004 by norm_num,
    Real.exp_add, Real.exp_nat_mul]
  have hf : Real.exp 0.004 ≤ 1 / (1 - 0.004) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  calc
    _ ≤ (2.7183 : ℝ) ^ 8 * (1 / (1 - 0.004)) :=
      mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le exp_one_upper.le 8)
        hf (Real.exp_pos _).le (by positivity)
    _ < 3000 := by norm_num

theorem quartic_exp_bound : (4 * (3 : ℝ) ^ ((1 : ℝ) / 4)) / Real.exp 1 < 2 := by
  have hroot : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 := by
    simpa only [Nat.cast_ofNat, one_div] using
      Real.rpow_inv_natCast_pow (x := 3) (n := 4) (by norm_num) (by norm_num)
  have h : (3 : ℝ) ^ ((1 : ℝ) / 4) < 4 / 3 := by
    apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [hroot]
    norm_num
  rw [div_lt_iff₀ (Real.exp_pos _)]
  linarith [exp_one_lower]

end Haldane
