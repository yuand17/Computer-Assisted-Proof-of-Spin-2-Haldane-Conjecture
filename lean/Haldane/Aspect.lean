import Haldane.Schedule

/-!
# The four aspect ratios of the finite schedule

Each thermal cap is proved by a finite rational Taylor estimate.
-/

namespace Haldane.Cert
open Real

/-- Bound the reciprocal by keeping positive Taylor terms at `z / 16`. -/
private theorem thermal_bound {z : ℝ} {c : ℕ} (hz : 0 < z)
    (h : 1 ≤ val c * (∑ i ∈ Finset.range 10, (z / 16) ^ i / (i.factorial : ℝ)) ^ 16) :
    exp (-z) ≤ val c := by
  have hn : 0 ≤ ∑ i ∈ Finset.range 10, (z / 16) ^ i / (i.factorial : ℝ) := by
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hp := pow_le_pow_left₀ hn
    (Real.sum_le_exp_of_nonneg (show 0 ≤ z / 16 by positivity) 10) 16
  rw [← exp_nat_mul, show ↑(16 : ℕ) * (z / 16) = z by ring] at hp
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left hp (by unfold val; positivity))

local macro "check_settings" : tactic =>
  `(tactic| (
    refine ⟨by norm_num, thermal_bound (by norm_num) ?_⟩
    norm_num [val, M, Finset.sum_range_succ, Nat.factorial]))

theorem settings1 : Settings (1598.4/444) 273237324 := by check_settings

theorem settings2 : Settings (2545.6/888) 568882483 := by check_settings

theorem settings3 : Settings (4144/1540) 678192674 := by check_settings

theorem settings4 : Settings (7340.8/2842) 755493187 := by check_settings

end Haldane.Cert
