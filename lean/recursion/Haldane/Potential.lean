import Haldane.LogBounds

/-!
# The invariant in the infinite continuation

This proves the second part of the fine-step argument in `SLOPE.md`. The
input to `potential_step` is the logarithmic estimate at the intermediate
corner. The conclusions control both the new corner and the lengths crossed
before time is changed. All decimal constants below are exact reals.
-/

namespace Haldane

open Real

/- Apply the tangent inequality x exp(1) ≤ exp(x) at x = log(3/q)/4.
   This bounds the error term even when q tends to zero. -/
private theorem potential_qr {q : ℝ} (hq : 0 < q) :
    q * log (3 / q) ≤ 2 * q ^ ((3 : ℝ) / 4) := by
  have he : q ^ ((1 : ℝ) / 4) * exp (log (3 / q) / 4) = (3 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [rpow_def_of_pos hq, rpow_def_of_pos (show (0 : ℝ) < 3 by norm_num), ← exp_add,
      log_div (by norm_num) hq.ne']
    congr 1
    ring
  have ht := mul_le_mul_of_nonneg_left (exp_one_mul_le_exp (x := log (3 / q) / 4))
    (rpow_pos_of_pos hq ((1 : ℝ) / 4)).le
  rw [he] at ht
  have hu : q ^ ((1 : ℝ) / 4) * log (3 / q) ≤ 2 := by
    apply (mul_le_mul_iff_left₀ (exp_pos 1)).mp
    linarith only [ht, (div_lt_iff₀ (exp_pos _)).mp quartic_exp_bound]
  have hprod : q ^ ((3 : ℝ) / 4) * q ^ ((1 : ℝ) / 4) = q := by
    rw [← rpow_add hq, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, rpow_one]
  have h := mul_le_mul_of_nonneg_left hu (rpow_pos_of_pos hq ((3 : ℝ) / 4)).le
  rw [← mul_assoc, hprod, mul_comm _ (2 : ℝ)] at h
  exact h

/- If the new log ratio grows by at least 2.17 ε, the correction in the
   potential shrinks by a factor at most 1 − 1.62 ε. -/
private theorem correction_shrink {q u ε : ℝ} (hq : 0 < q) (hu : 0 < u)
    (hε : 0 ≤ ε) (hε' : ε ≤ 0.001)
    (hg : log (3 / q) + 2.17 * ε ≤ log (3 / u)) :
    u ^ ((3 : ℝ) / 4) ≤ q ^ ((3 : ℝ) / 4) * (1 - 1.62 * ε) := by
  have hp := rpow_pos_of_pos hq ((3 : ℝ) / 4)
  have hp' := rpow_pos_of_pos hu ((3 : ℝ) / 4)
  have hl : 1.6275 * ε ≤ log (q ^ ((3 : ℝ) / 4) / u ^ ((3 : ℝ) / 4)) := by
    rw [log_div hp.ne' hp'.ne', log_rpow hq, log_rpow hu]
    rw [log_div (by norm_num) hq.ne', log_div (by norm_num) hu.ne'] at hg
    linarith only [hg]
  have he := (le_log_iff_exp_le (div_pos hp hp')).mp hl
  have h₁ := (le_div_iff₀ hp').mp ((add_one_le_exp _).trans he)
  have h₂ : 1 ≤ (1.6275 * ε + 1) * (1 - 1.62 * ε) := by
    linarith only [hε, mul_nonneg hε (sub_nonneg.mpr hε')]
  have h₃ : 0 ≤ 1 - 1.62 * ε := by linarith only [hε']
  linarith only [mul_le_mul_of_nonneg_right h₁ h₃, mul_le_mul_of_nonneg_left h₂ hp'.le]

private theorem tail_log_update {v : ℝ} (hv : 0 < v) (j : ℝ) :
    log (3 / (3 * (v / 3) ^ j)) = j * log (3 / v) := by
  have hv' : 0 < v / 3 := by positivity
  rw [log_div (by norm_num) (by positivity),
    log_mul (by norm_num) (rpow_pos_of_pos hv' j).ne', log_rpow hv',
    log_div hv.ne' (by norm_num), log_div (by norm_num) hv.ne']
  ring

/-- A simultaneous increase by a factor `j` never decreases the potential
per unit time. The last inequality also works for a width-only move. -/
theorem potential_step {q j v : ℝ} (hq : 0 < q) (hQ : q ≤ 0.1) (hj : 1 ≤ j)
    (hJ : j ≤ 1.001) (hv : 0 < v)
    (hs : log (3 / v) ≥ log (3 / q) - (1 + 0.65 * q * log (3 / q)) * (j - 1)) :
    0 < 3 * (v / 3) ^ j ∧ 3 * (v / 3) ^ j ≤ q ∧
    j * Phi q ≤ Phi (3 * (v / 3) ^ j) ∧ Phi q < log (3 / v) := by
  let u := 3 * (v / 3) ^ j
  have hu : 0 < u := by unfold u; positivity
  have hε := sub_nonneg.mpr hj
  have hε' : j - 1 ≤ 0.001 := by linarith only [hJ]
  have hj0 : 0 ≤ j := by linarith only [hj]
  have hr := logr_lower hq hQ
  have hk : 1 + 0.65 * q * log (3 / q) ≤ 1.2275 := by
    linarith only [qr_upper hq hQ]
  have hjk : j * (1 + 0.65 * q * log (3 / q)) ≤ 1.23 := by
    linarith only [mul_le_mul_of_nonneg_left hk hj0, hJ]
  have hstep : j * (log (3 / q) - (1 + 0.65 * q * log (3 / q)) * (j - 1))
      ≤ log (3 / u) := by
    rw [show log (3 / u) = j * log (3 / v) from tail_log_update hv j]
    exact mul_le_mul_of_nonneg_left hs hj0
  have hg : log (3 / q) + 2.17 * (j - 1) ≤ log (3 / u) := by
    linarith only [hstep, mul_le_mul_of_nonneg_right hjk hε,
      mul_le_mul_of_nonneg_right hr.le hε]
  refine ⟨hu, ?_, ?_, ?_⟩
  · apply (log_le_log_iff hu hq).mp
    rw [log_div (by norm_num) hq.ne', log_div (by norm_num) hu.ne'] at hg
    linarith only [hg, hε]
  · have h₁ := correction_shrink hq hu hε hε' hg
    have h₂ : 0.65 * j * q * log (3 / q) ≤ 1.31 * q ^ ((3 : ℝ) / 4) := by
      have hp := (rpow_pos_of_pos hq ((3 : ℝ) / 4)).le
      linarith only [mul_le_mul_of_nonneg_left (potential_qr hq) hj0,
        mul_le_mul_of_nonneg_right hJ hp, hp]
    change j * Phi q ≤ Phi u
    unfold Phi
    linarith only [hstep, h₁, mul_le_mul_of_nonneg_right h₂ hε,
      mul_nonneg hε (sub_nonneg.mpr hJ)]
  · unfold Phi
    linarith only [hs, mul_le_mul_of_nonneg_right hk hε, hε',
      (rpow_pos_of_pos hq ((3 : ℝ) / 4)).le]

private theorem fourth_power_three_quarters {q : ℝ} (hq : 0 ≤ q) :
    (q ^ ((3 : ℝ) / 4)) ^ 4 = q ^ 3 := by
  rw [← rpow_mul_natCast hq, show (3 : ℝ) / 4 * ↑(4 : ℕ) = 3 by norm_num, rpow_ofNat]

/-- The earlier terminal threshold of one tenth. -/
theorem potential_plain {q : ℝ} (hq : 0 < q) (hQ : q ≤ 0.1) : 2.31 < Phi q := by
  have hp : q ^ ((3 : ℝ) / 4) < 0.178 := by
    apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [fourth_power_three_quarters hq.le]
    exact lt_of_le_of_lt (pow_le_pow_left₀ hq.le hQ 3) (by norm_num)
  unfold Phi
  linarith only [hp, logr_lower hq hQ]

/-- The sharper schedule ends at one thousandth. -/
theorem potential_fresh : 7 < Phi 0.001 := by
  have hp : (0.001 : ℝ) ^ ((3 : ℝ) / 4) < 0.006 := by
    apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [fourth_power_three_quarters (by norm_num)]
    norm_num
  unfold Phi
  rw [show (3 : ℝ) / 0.001 = 3000 by norm_num]
  linarith only [hp, log3000_lower]

end Haldane
