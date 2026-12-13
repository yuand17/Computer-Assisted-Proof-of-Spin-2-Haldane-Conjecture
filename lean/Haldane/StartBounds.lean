import Haldane.Seeds

/-!
# Rational estimates for the initial pressure and the four alternatives

The decimal endpoints here are exact rational numbers. Each exponential
estimate is proved by range reduction, Mathlib's bound for the Taylor
remainder and inequalities between rational powers.
-/

namespace Haldane
open Real

private noncomputable def expPoly (y : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 10, y ^ i / (i.factorial : ℝ)) +
    |y| ^ 10 * (11 / ((Nat.factorial 10 : ℝ) * 10))

private theorem exp_thirtyseconds {x t : ℝ} (h : |x / 32| ≤ 1)
    (ht : expPoly (x / 32) ^ 32 ≤ t) : exp x ≤ t := by
  have hu : exp (x / 32) ≤ expPoly (x / 32) := by
    have hr := (abs_le.mp (Real.exp_bound h (n := 10) (by decide))).2
    exact sub_le_iff_le_add'.mp hr
  have hpow := pow_le_pow_left₀ (exp_pos _).le hu 32
  rw [← exp_nat_mul, show ↑(32 : ℕ) * (x / 32) = x by ring] at hpow
  exact hpow.trans ht

local macro "bound_exp" : tactic =>
  `(tactic| exact exp_thirtyseconds (by norm_num)
    (by norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]))

/- A common monotonicity proof. The upper bound M is used at the current
   corner before the separate rounding to the next coefficient V. -/
private theorem row_of_bounds {n v d τ B V p s : ℝ} (a b c f g h M : ℝ)
    (hv : 0 ≤ v) (hd : 0 ≤ τ * d)
    (ha : exp (τ * d) ≤ a) (hb : exp (-2 * τ / n) ≤ b) (hc : exp (τ / n) ≤ c)
    (hf : exp ((τ - B) / n) ≤ f) (hg : exp (2 * B * d) ≤ g) (hh : exp (-4 * B / n) ≤ h)
    (hM : a * (1 + v * b) ^ 2 - 1 ≤ M) (hV : M * c ≤ V)
    (hp : p ≤ 1 / (1 + M * f) ^ 2) (hs : s ≤ 1 / (g * (1 + v * h) ^ 2)) :
    RowTest n v d τ B V p s := by
  have ha0 := (exp_pos _).trans_le ha
  have hg0 := (exp_pos _).trans_le hg
  have hm0 : 0 ≤ excess n v d τ := by
    unfold excess
    rw [sub_nonneg]
    have he := Real.one_le_exp hd
    have he' : 1 ≤ 1 + v * exp (-2 * τ / n) := le_add_of_nonneg_right (by positivity)
    calc
      (1 : ℝ) = 1 * 1 ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  have hm : excess n v d τ ≤ M := by
    unfold excess
    exact le_trans (by gcongr) hM
  have hM0 := hm0.trans hm
  refine ⟨(mul_le_mul hm hc (exp_pos _).le hM0).trans hV, hp.trans ?_, hs.trans ?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    gcongr
  · apply one_div_le_one_div_of_le (by positivity)
    gcongr

set_option maxHeartbeats 1500000 in
theorem row_test1 : RowTest 296 5000 (189/592000) 1500.72 1598.4 210 (264270/1000000) (360376/1000000) := by
  apply row_of_bounds 1.6146464236800418 0.0000394688422944 159.1744865176244394 0.7189244523556597
    2.7748619549567641 0.0000000004161402 1.3148106559
  all_goals first | bound_exp | norm_num

set_option maxHeartbeats 1500000 in
theorem row_test2 : RowTest 592 210 (23/118400) 2072 2545.6 38 (441682/1000000) (371942/1000000) := by
  apply row_of_bounds 1.4955604207838684 0.0009118828774365 33.1154850741442725 0.4493294134461858
    2.6885472715903053 0.0000000338949772 1.1231892488
  all_goals first | bound_exp | norm_num

set_option maxHeartbeats 1500000 in
theorem row_test3 : RowTest 1184 38 (1/9250) 3149.44 4144 14 (494723/1000000) (408172/1000000) := by
  apply row_of_bounds 1.4056235329050532 0.0048927586179933 14.2963033949666999 0.4317109551396032
    2.4497867991120088 0.0000008315295507 0.9768938113
  all_goals first | bound_exp | norm_num

set_option maxHeartbeats 1500000 in
theorem row_test4 : RowTest 2368 14 (1/17760) 5185.92 7340.8 8 (555164/1000000) (437454/1000000) := by
  apply row_of_bounds 1.3391043567423114 0.0125253711464331 8.9352220499118636 0.4025246265578601
    2.285689356665542 0.0000041185928262 0.8499188863
  all_goals first | bound_exp | norm_num

end Haldane
