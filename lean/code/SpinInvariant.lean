import SpinCrossing

/-! Cost of a single simultaneous crossing, now in real variables.
The proof takes a lower purity estimate, not a derivative estimate. -/
namespace SpinTwo.Tail
open Real
noncomputable section

def nextQ (v e : ℝ) := 3*(v/3)^((1:ℝ)+e)
def rate (q T : ℝ) := Phi q / T

/-- The two-exponential expression is exactly the crossing function
m(1+e) used in SLOPE §1. -/
theorem crossed_eq {q : ℝ} (hp : 0 < q) (e : ℝ) :
    crossed q e = (1+3*(q/3)^((2:ℝ)*(1+e)))/(1+q)^((2:ℝ)*(1+e)) := by
  have lp : 0 < 1+q := by positivity
  have qp : 0 < q/3 := by positivity
  have one (x : ℝ) (hx : 0 < x) :
      x^((2:ℝ)*(1+e)) = x^2 * exp (2*e*log x) := by
    rw [show (2:ℝ)*(1+e) = (↑(2:ℕ):ℝ) + 2*e by norm_num; ring,
        rpow_add hx, rpow_natCast, rpow_def_of_pos hx]
    ring_nf
  rw [one _ lp, one _ qp]
  have l : log (q/3) = -R q := by
    unfold R
    rw [log_div hp.ne' (by norm_num), log_div (by norm_num) hp.ne']
    ring
  unfold crossed
  rw [l, show -2*e*(log (1+q)+R q) = -(2*e*log (1+q))+2*e*(-R q) by ring,
    exp_add, show -2*e*log (1+q) = -(2*e*log (1+q)) by ring, exp_neg]
  field_simp

theorem crossing_cost {q e v : ℝ} (hq : 0 < q) (small : q ≤ 0.1)
    (he : 0 ≤ e) (step : e ≤ 0.001)
    (hv : 0 < v) (bound : crossed q e ≤ P v) :
    R q - K q*e ≤ R v := by
  have h := crossing hq small he step bound
  have rat : v/q ≤ 1+e*K q := by
    apply (div_le_iff₀ hq).mpr
    rw [mul_comm]
    exact h
  have t := log_le_sub_one_of_pos (show 0 < v/q by positivity)
  rw [log_div hv.ne' hq.ne'] at t
  have iden : R q - R v = log v - log q := by
    unfold R
    rw [log_div (by norm_num) hq.ne', log_div (by norm_num) hv.ne']
    ring
  linarith only [iden, t, rat]

theorem log_next {v : ℝ} (hv : 0 < v) (e : ℝ) :
    R (nextQ v e) = (1+e)*R v := by
  unfold nextQ R
  rw [log_div (by norm_num) (by positivity), log_mul (by norm_num) (by positivity),
      log_rpow (by positivity), log_div hv.ne' (by norm_num), log_div (by norm_num) hv.ne']
  ring

/-- Control the power correction via exp(x) ≥ 1+x. -/
theorem decay {q p e : ℝ} (hq : 0 < q) (hp : 0 < p) (he : 0 ≤ e) (step : e ≤ 0.001)
    (growth : R q+2.17*e ≤ R p) :
    500*V p ≤ 500*V q - 810*e*V q := by
  have vp : 0 < V p := rpow_pos_of_pos hp _
  have vq : 0 < V q := rpow_pos_of_pos hq _
  have logratio : 1.6275*e ≤ log (V q / V p) := by
    rw [log_div vq.ne' vp.ne']
    unfold V
    rw [log_rpow hq, log_rpow hp]
    unfold R at growth
    rw [log_div (by norm_num) hq.ne', log_div (by norm_num) hp.ne'] at growth
    linarith
  have ex := add_one_le_exp (log (V q/V p))
  rw [exp_log (div_pos vq vp)] at ex
  have op : (1+1.6275*e)*V p ≤ V q :=
    (le_div_iff₀ vp).mp (by linarith only [ex,logratio])
  have small : 0 ≤ 1-1.62*e := by linarith
  have one : 1 ≤ (1-1.62*e)*(1+1.6275*e) := by
    linarith only [mul_nonneg he (sub_nonneg.mpr step), he]
  linarith only [mul_le_mul_of_nonneg_left op small, mul_le_mul_of_nonneg_right one vp.le]

set_option maxHeartbeats 800000 in
theorem preserve {q e v T : ℝ} (hq : 0 < q) (small : q ≤ 0.1)
    (he : 0 ≤ e) (step : e ≤ 0.001) (time : 0 < T)
    (hv : 0 < v) (bound : crossed q e ≤ P v) :
    0 < nextQ v e ∧ nextQ v e ≤ q ∧ rate q T ≤ rate (nextQ v e) ((1+e)*T) := by
  have pos : 0 < nextQ v e := by unfold nextQ; positivity
  have cost' := crossing_cost hq small he step hv bound
  have linear : (1+e)*(R q-K q*e) ≤ R (nextQ v e) := by
    rw [log_next hv]
    exact mul_le_mul_of_nonneg_left cost' (by linarith)
  have k := cost_factor hq small
  have budget : (1+e)*K q ≤ 1.23 := by nlinarith [k.1,k.2]
  have growth : R q+2.17*e ≤ R (nextQ v e) := by
    linarith only [mul_le_mul_of_nonneg_right (cost hq small).1.le he,
      mul_le_mul_of_nonneg_right budget he,linear]
  have order : nextQ v e ≤ q := by
    have r : R q ≤ R (nextQ v e) := by linarith
    unfold R at r
    rw [log_div (by norm_num) hq.ne', log_div (by norm_num) pos.ne'] at r
    exact (log_le_log_iff pos hq).mp (by linarith)
  refine ⟨pos,order,?_⟩
  have iden (a t : ℝ) (ht : 0 < t) :
      1000*t*rate a t = Phi1000 (R a) (V a) := by
    unfold rate Phi Phi1000
    field_simp
    ring
  apply tail_step (v := V q) (u := q*R q) (j := 1+e) (by linarith) (by linarith)
    (rpow_pos_of_pos hq _).le (control hq) _ _ time (iden q T time)
    (iden (nextQ v e) ((1+e)*T) (by positivity))
  · unfold K at linear
    linarith only [linear]
  · rw [show 1+e-1 = e by ring]
    exact decay hq pos he step growth

end
end SpinTwo.Tail
#print axioms SpinTwo.Tail.crossed_eq
#print axioms SpinTwo.Tail.preserve
