import Haldane.Seeds

/-!
# Rational estimates for the initial pressure and the three alternatives

The decimal endpoints here are exact rational numbers. Each exponential
estimate is proved by range reduction, Mathlib's bound for the Taylor
remainder and inequalities between rational powers.
-/

namespace Haldane
open Real

private noncomputable def expPoly (y : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 10, y ^ i / (i.factorial : ℝ)) +
    |y| ^ 10 * (11 / ((Nat.factorial 10 : ℝ) * 10))

private theorem exp_sixteenths {x t : ℝ} (h : |x / 16| ≤ 1)
    (ht : expPoly (x / 16) ^ 16 ≤ t) : exp x ≤ t := by
  have hu : exp (x / 16) ≤ expPoly (x / 16) := by
    have hr := (abs_le.mp (Real.exp_bound h (n := 10) (by decide))).2
    exact sub_le_iff_le_add'.mp hr
  have hpow := pow_le_pow_left₀ (exp_pos _).le hu 16
  rw [← exp_nat_mul, show ↑(16 : ℕ) * (x / 16) = x by ring] at hpow
  exact hpow.trans ht

local macro "bound_exp" : tactic =>
  `(tactic| exact exp_sixteenths (by norm_num)
    (by norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]))

private theorem reciprocal_lower {x y : ℝ} (h : exp (-x) ≤ y) : 1 / y ≤ exp x := by
  rw [one_div, inv_le_comm₀ ((exp_pos _).trans_le h) (exp_pos _), ← exp_neg]
  exact h

/-- Raising both sides to the 28th power leaves a rational comparison. -/
private theorem root_comparison : (4.1375 : ℝ) ^ ((312 : ℝ) / 224) ≤ 7.23 := by
  apply le_of_pow_le_pow_left₀ (n := 28) (by decide) (by norm_num)
  rw [← rpow_mul_natCast (by norm_num),
    show (312 : ℝ) / 224 * ↑(28 : ℕ) = 39 by norm_num, rpow_ofNat]
  norm_num

set_option maxHeartbeats 1000000 in
/-- The 224-site upper bound at time 448, followed by the spatial power
comparison at exponent 312/224 and the 312-site pressure envelope. -/
theorem first_test : FirstTest := by
  have h₁ : exp (448 * 0.00132) ≤ 1.80645 := by bound_exp
  have h₂ : exp (-8 * 0.00132) ≤ 0.989496 := by bound_exp
  have h₃ : exp ((8 - 448) / 112) ≤ 0.019672 := by bound_exp
  have h₄ : 1 / 0.88965 ≤ exp (448 * 0.000261) := reciprocal_lower (by bound_exp)
  have h₅ : 1 / 17.669 ≤ exp (-2 * 448 / 312) := reciprocal_lower (by bound_exp)
  have h0 : 0 ≤ 67.3 * exp (-8 * 0.00132) - 1 := by
    linarith only [add_one_le_exp (-8 * 0.00132)]
  have hu : exp (448 * 0.00132) * (1 + (67.3 * exp (-8 * 0.00132) - 1) *
      exp ((8 - 448) / 112)) ≤ 4.1375 := by
    calc
      _ ≤ (1.80645 : ℝ) * (1 + (67.3 * 0.989496 - 1) * 0.019672) := by gcongr
      _ ≤ (4.1375 : ℝ) := by norm_num
  unfold FirstTest
  calc
    _ ≤ (4.1375 : ℝ) ^ ((312 : ℝ) / 224) :=
      rpow_le_rpow (by positivity) hu (by norm_num)
    _ ≤ 7.23 := root_comparison
    _ ≤ 1 / 0.88965 * (1 + 96 * (1 / 17.669)) := by norm_num
    _ ≤ _ := by gcongr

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
theorem row_test1 : RowTest 312 96 0.000392 966 1210 24.11 0.445 0.387 := by
  apply row_of_bounds 1.460344 0.00204511 22.11274 0.457467 2.58220 0.00000019 1.09006
  all_goals first | bound_exp | norm_num

set_option maxHeartbeats 1500000 in
theorem row_test2 : RowTest 624 24.11 0.000210 1528 2184 10.65 0.572 0.399 := by
  apply row_of_bounds 1.378341 0.00746571 11.5735 0.34949 2.50248 0.00000084 0.9192
  all_goals first | bound_exp | norm_num

set_option maxHeartbeats 1500000 in
theorem row_test3 : RowTest 1248 10.65 0.000100 2596 4114 6.12 0.664 0.438 := by
  apply row_of_bounds 1.296412 0.01560356 8.00550 0.296311 2.27687 0.00000188 0.76309
  all_goals first | bound_exp | norm_num

end Haldane
