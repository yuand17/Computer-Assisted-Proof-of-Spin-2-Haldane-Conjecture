import Haldane.Schedule

/-!
# The three aspect ratios of the finite schedule

Each thermal cap is an upper bound, while the number used to cover the
intermediate lengths is a lower bound. Both directions are checked here
using finite rational Taylor estimates.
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

/-- At `x = -z/6200` an absolute Taylor remainder of order five suffices. -/
private theorem cutoff_bound {x : ℝ} {b : ℕ} (hx : |x| ≤ 1)
    (h : val b ≤ (∑ i ∈ Finset.range 5, x ^ i / (i.factorial : ℝ)) -
      |x| ^ 5 * (6 / ((Nat.factorial 5 : ℝ) * 5))) : val b ≤ exp x := by
  have he : -(|x| ^ 5 * (6 / ((Nat.factorial 5 : ℝ) * 5))) ≤ exp x -
      (∑ i ∈ Finset.range 5, x ^ i / (i.factorial : ℝ)) :=
    (abs_le.mp (Real.exp_bound hx (n := 5) (by decide))).1
  linarith only [h, he]

local macro "check_settings" : tactic =>
  `(tactic| (
    refine ⟨by norm_num, thermal_bound (by norm_num) ?_, cutoff_bound (by norm_num) ?_⟩
    all_goals norm_num [val, M, Finset.sum_range_succ, Nat.factorial]))

theorem settings1 : Settings (1210/452) 68769761039063 999568320434146 := by check_settings

theorem settings2 : Settings (2184/838) 73814119052815 999579732651392 := by check_settings

theorem settings3 : Settings (4114/1632) 80392585006945 999593496623289 := by check_settings

end Haldane.Cert
