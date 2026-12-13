import Haldane.LogBounds

/-!
# Cost of a single width or time crossing

The derivative argument in Section 1 of `SLOPE.md` can be replaced by a
direct choice of an upper inverse.  Write `r = log (3 / q)` and `ε = j - 1`.
We take `v = q * exp ((1 + 0.65 * q * r) * ε)`.  It suffices to prove
`P v ≤ m q j`.  The proof bounds the logarithms of both sides relative to
`log (P q)` and compares their costs by a rational polynomial inequality.
This also treats the endpoint `ε = 0`.
-/

namespace Haldane

open Real

private theorem log_diff_upper {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    log (1 + a) - log (1 + b) ≤ a - b := by
  have ha := hb.trans hba
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg hb (sub_nonneg.mpr hba)]

private theorem log_diff_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) / (1 + a) ≤ log (1 + a) - log (1 + b) := by
  have h := log_le_sub_one_of_pos (show 0 < (1 + b) / (1 + a) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  have he : (1 + b) / (1 + a) - 1 = -((a - b) / (1 + a)) := by
    field_simp
    ring
  linarith only [h, he]

private theorem log_plus_small {q : ℝ} (hq : 0 < q) (hQ : q ≤ 0.1) :
    log (1 + q) ≤ q - 0.45 * q ^ 2 := by
  apply (log_le_iff_le_exp (by positivity)).2
  have h : 0.95 * q ≤ q - 0.45 * q ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hQ hq.le, hq]
  have h0 : 0 ≤ q - 0.45 * q ^ 2 := le_trans (by positivity) h
  refine le_trans ?_ (quadratic_le_exp_of_nonneg h0)
  linarith only [mul_self_le_mul_self (by positivity) h, sq_nonneg q]

/-- A lower bound for the intermediate moment. The numerator loses at most
`2 * ε * r * q^2 / 3` in logarithmic units. -/
private theorem moment_log_lower {q j : ℝ} (hq : 0 < q) (hQ : q ≤ 0.1) (hj : 1 ≤ j) :
    log (P q) - 2 * (j - 1) * (q + q ^ 2 * (log (3 / q) / 3 - 0.45)) ≤
      log (m q j) := by
  let r := log (3 / q)
  let t := 2 * r * (j - 1)
  have hr : 0 < r := lt_trans (by norm_num) (logr_lower hq hQ)
  have hε := sub_nonneg.mpr hj
  have ht : 0 ≤ t := by unfold t; positivity
  have hpow : 3 * (q / 3) ^ (2 * j) = q ^ 2 / 3 * exp (-t) := by
    have hl : log (q / 3) = -r := by
      unfold r
      rw [log_div hq.ne' (by norm_num), log_div (by norm_num) hq.ne']
      ring
    rw [show 2 * j = 2 + 2 * (j - 1) by ring, rpow_add (by positivity), rpow_two,
      rpow_def_of_pos (show 0 < q / 3 by positivity) (2 * (j - 1)), hl,
      show -r * (2 * (j - 1)) = -t by unfold t; ring]
    ring
  have hsub : q ^ 2 / 3 * exp (-t) ≤ q ^ 2 / 3 :=
    mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hn := log_diff_upper (by positivity) hsub
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (show 0 ≤ q ^ 2 / 3 by positivity)
  have hd := mul_le_mul_of_nonneg_left (log_plus_small hq hQ) hε
  unfold P m
  rw [hpow, log_div (show 1 + q ^ 2 / 3 ≠ 0 by positivity) (by positivity),
    log_div (show 1 + q ^ 2 / 3 * exp (-t) ≠ 0 by positivity) (by positivity),
    log_pow, log_rpow (by positivity)]
  norm_num
  unfold t r at hn he ⊢
  linarith only [hn, he, hd]

/-- An upper bound for the logarithm of the proposed new purity. -/
private theorem purity_log_upper {q v : ℝ} (hq : 0 < q) (hqv : q ≤ v) :
    log (P v) ≤ log (P q) - 2 * ((v - q) / (1 + v) - (v ^ 2 - q ^ 2) / 6) := by
  have hv := hq.trans_le hqv
  have hn := log_diff_upper (show 0 ≤ q ^ 2 / 3 by positivity)
    (show q ^ 2 / 3 ≤ v ^ 2 / 3 by gcongr)
  have hd := log_diff_lower hv.le hq.le
  unfold P
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow]
  norm_num
  linarith only [hn, hd]

/-- The rational estimate after factoring `q` out of the cost.  After
multiplication by `1 + 1.002 * q`, the difference is `q` times the polynomial
in `hp`.  Its coefficient of `q` is negative and `q^2 ≤ 0.01`. -/
private theorem slope_polynomial {q r : ℝ} (hq : 0 < q) (hQ : q ≤ 0.1) (hr : 3.4 ≤ r) :
    1 + q * (r / 3 - 0.45) ≤
      (1 + 0.65 * q * r) * (1 / (1 + 1.002 * q) - 0.334 * q) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hQ)
    (show 0 ≤ 0.5511 * r - 0.116232 by linarith only [hr])
  have h₂ := mul_nonneg (show 0 ≤ 0.01 - q ^ 2 by
      linarith only [mul_self_le_mul_self hq.le hQ])
    (show 0 ≤ r by linarith only [hr])
  have hp : 0 ≤ 19 / 60 * r - 0.886 + (0.116232 - 0.5511 * r) * q
      - 0.2175342 * q ^ 2 * r := by
    linarith only [hr, h₁, h₂]
  rw [mul_sub (1 + 0.65 * q * r), le_sub_iff_add_le, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hq.le hp]

private theorem compare_log_costs {q v r ε : ℝ} (hq : 0 < q) (hQ : q ≤ 0.1)
    (hr : 3.4 ≤ r) (hε : 0 ≤ ε) (hv : 0 < v) (hV : v ≤ 1.002 * q)
    (hstep : q * ((1 + 0.65 * q * r) * ε) ≤ v - q) :
    ε * (q + q ^ 2 * (r / 3 - 0.45)) ≤ (v - q) / (1 + v) - (v ^ 2 - q ^ 2) / 6 := by
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hsmall : 1 / (1 + 1.002 * q) - 0.334 * q ≤ 1 / (1 + v) - (v + q) / 6 := by
    apply sub_le_sub
    · exact one_div_le_one_div_of_le (by positivity) (by linarith only [hV])
    · linarith only [hV, hq]
  have hpos : 0 ≤ 1 / (1 + v) - (v + q) / 6 := by
    apply le_trans _ hsmall
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith only [hQ, mul_self_le_mul_self hq.le hQ]
  calc
    _ = ε * q * (1 + q * (r / 3 - 0.45)) := by ring
    _ ≤ ε * q * ((1 + 0.65 * q * r) * (1 / (1 + v) - (v + q) / 6)) :=
      mul_le_mul_of_nonneg_left ((slope_polynomial hq hQ hr).trans
        (mul_le_mul_of_nonneg_left hsmall (by positivity))) (by positivity)
    _ = q * ((1 + 0.65 * q * r) * ε) * (1 / (1 + v) - (v + q) / 6) := by ring
    _ ≤ (v - q) * (1 / (1 + v) - (v + q) / 6) := mul_le_mul_of_nonneg_right hstep hpos
    _ = _ := by ring

/-- An explicit admissible inverse for the intermediate crossing. -/
theorem slope_step {q j : ℝ} (hq : 0 < q) (hQ : q ≤ 0.1) (hj : 1 ≤ j) (hJ : j ≤ 1.001) :
    ∃ v : ℝ, q ≤ v ∧ v < 1 / 4 ∧ P v ≤ m q j ∧
      log (3 / v) ≥ log (3 / q) - (1 + 0.65 * q * log (3 / q)) * (j - 1) := by
  let r := log (3 / q)
  let d := (1 + 0.65 * q * r) * (j - 1)
  let v := q * exp d
  have hr : 3.4 ≤ r := (logr_lower hq hQ).le
  have hr0 : 0 < r := by linarith only [hr]
  have hε := sub_nonneg.mpr hj
  have hd : 0 ≤ d := by unfold d; positivity
  have hK : 1 + 0.65 * q * r ≤ 1.23 := by
    unfold r
    linarith only [qr_upper hq hQ]
  have hd' : d ≤ 0.00123 := by
    unfold d
    linarith only [hJ, mul_le_mul_of_nonneg_right hK hε]
  have hexp : exp d ≤ 1.002 := by
    refine (exp_bound_div_one_sub_of_interval hd (by linarith only [hd'])).trans ?_
    rw [div_le_iff₀ (by linarith only [hd'])]
    linarith only [hd']
  have hqv : q ≤ v := le_mul_of_one_le_right hq.le (one_le_exp hd)
  have hv := hq.trans_le hqv
  have hV : v ≤ 1.002 * q := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_left hexp hq.le]
  have hstep : q * d ≤ v - q := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp d) hq.le]
  refine ⟨v, hqv, by linarith only [hV, hQ], ?_, ?_⟩
  · apply (log_le_log_iff (by unfold P; positivity) (by unfold m; positivity)).mp
    have hc := compare_log_costs hq hQ hr hε hv hV hstep
    unfold r at hc
    linarith only [purity_log_upper hq hqv, hc, moment_log_lower hq hQ hj]
  · change log (3 / (q * exp d)) ≥ log (3 / q) - d
    rw [log_div (by norm_num) (by positivity), log_mul hq.ne' (exp_pos _).ne', log_exp,
      log_div (by norm_num) hq.ne']
    linarith

end Haldane
