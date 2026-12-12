import SpinLog

/-! One small crossing, avoiding differentiation of the inverse purity.
We compare P at q*(1+e*K(q)) directly with the two exponential terms
of the lower bound. Here j=1+e and e is at most 1/1000. -/
namespace SpinTwo.Tail
open Real
noncomputable section

def P (v : ℝ) := (1+v^2/3)/(1+v)^2
def crossed (q e : ℝ) :=
  (exp (-2*e*log (1+q)) + q^2/3*exp (-2*e*(log (1+q)+R q))) / (1+q)^2
def slope (q : ℝ) := log (1+q)*(1+q^2/3)+R q*q^2/3
def trial (q e : ℝ) := q*(1+e*K q)

theorem cost_factor {q : ℝ} (hq : 0 < q) (small : q ≤ 0.1) :
    1 ≤ K q ∧ K q ≤ 1.2275 := by
  obtain ⟨lo, up⟩ := cost hq small
  unfold K
  constructor <;> nlinarith

theorem trial_bounds {q e : ℝ} (hq : 0 < q) (small : q ≤ 0.1)
    (he : 0 ≤ e) (step : e ≤ 0.001) :
    q ≤ trial q e ∧ trial q e ≤ 1.002*q := by
  obtain ⟨lo, up⟩ := cost_factor hq small
  unfold trial
  have b : 1+e*K q ≤ 1.002 := by nlinarith
  exact ⟨by nlinarith [mul_nonneg hq.le (mul_nonneg he (show 0 ≤ K q by linarith))],
    by linarith only [mul_le_mul_of_nonneg_left b hq.le]⟩

theorem ratio {q b : ℝ} (hq : 0 < q) (small : q ≤ 0.1)
    (lo : q ≤ b) (hi : b ≤ 1.002*q) :
    (1+b)^2 ≤ (1+1.4*q)*(1+(q+b-q*b)/3) := by
  have h : 1+0.63*q ≤ 1+(q+b-q*b)/3 := by
    linarith [mul_le_mul_of_nonneg_right small (hq.le.trans lo)]
  calc
    _ ≤ (1+1.002*q)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ ≤ (1+1.4*q)*(1+0.63*q) := by
      linarith only [mul_nonneg hq.le (sub_nonneg.mpr small), hq]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem slope_budget {q : ℝ} (hq : 0 < q) (small : q ≤ 0.1) :
    slope q * (1+1.4*q) ≤ q*K q := by
  have r := (cost hq small).1
  have a : slope q ≤ q*(1+q*(R q/3-0.425)) := by
    unfold slope
    have t := mul_le_mul_of_nonneg_right (log_small hq.le small)
      (show 0 ≤ 1+q^2/3 by positivity)
    linarith only [t, mul_nonneg (sq_nonneg q) (sub_nonneg.mpr small),
      sq_nonneg q, show 0 ≤ q^4 by positivity]
  have b : 1.4+(1+1.4*q)*(R q/3-0.425) ≤ 0.65*R q := by
    linarith only [r, mul_le_mul_of_nonneg_right small
      (show 0 ≤ R q/3-0.425 by linarith)]
  unfold K
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ 1+1.4*q by positivity),
    mul_le_mul_of_nonneg_left b (sq_nonneg q)]

set_option maxHeartbeats 800000 in
theorem trial_below {q e : ℝ} (hq : 0 < q) (small : q ≤ 0.1)
    (he : 0 ≤ e) (step : e ≤ 0.001) : P (trial q e) ≤ crossed q e := by
  let b := trial q e
  obtain ⟨lo,hi⟩ := trial_bounds hq small he step
  have bp : 0 < b := hq.trans_le lo
  have k := (cost_factor hq small).1
  have ratio' : (1+b)^2 ≤ (1+1.4*q)*(1+(q+b-q*b)/3) := ratio hq small lo hi
  have nn : 0 ≤ 1+(q+b-q*b)/3 := by
    linarith only [hq, bp, mul_le_mul_of_nonneg_right small bp.le]
  have sl : 0 ≤ slope q := by
    have l : 0 ≤ log (1+q) := log_nonneg (by linarith)
    have r : 0 < R q := lt_trans (by norm_num) (cost hq small).1
    unfold slope
    positivity
  have gain : slope q*(1+b)^2 ≤ q*K q*(1+(q+b-q*b)/3) := by
    calc
      _ ≤ slope q*((1+1.4*q)*(1+(q+b-q*b)/3)) :=
        mul_le_mul_of_nonneg_left ratio' sl
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (slope_budget hq small) nn
  have d : b-q = e*(q*K q) := by unfold b trial; ring
  have hgain : e*slope q*(1+b)^2 ≤ (b-q)*(1+(q+b-q*b)/3) := by
    rw [d, mul_assoc e, mul_assoc e]
    exact mul_le_mul_of_nonneg_left gain he
  change P b ≤ crossed q e
  calc
    _ ≤ (1+q^2/3-2*e*slope q)/(1+q)^2 := by
      unfold P
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [hgain]
    _ ≤ _ := by
      unfold crossed slope
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [add_one_le_exp (-2*e*log (1+q)),
        mul_le_mul_of_nonneg_left (add_one_le_exp (-2*e*(log (1+q)+R q))) (sq_nonneg q)]

/-- A crossing purity at least crossed(q,e) and at most P(v) forces
v ≤ q(1+eK). No choice of inverse branch is required here. -/
theorem crossing {q e v : ℝ} (hq : 0 < q) (small : q ≤ 0.1)
    (he : 0 ≤ e) (step : e ≤ 0.001)
    (bound : crossed q e ≤ P v) : v ≤ trial q e := by
  let b := trial q e
  have h : P b ≤ P v := (trial_below hq small he step).trans bound
  have bb := trial_bounds hq small he step
  have bp : 0 < b := hq.trans_le bb.1
  have bl : b < 1 := bb.2.trans_lt (by linarith)
  by_contra! gt
  have gt' : b < v := gt
  have vp := bp.trans gt'
  have positive : 0 < 3+b+v-b*v := by nlinarith
  unfold P at h
  have hm := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  linarith only [hm, mul_pos (sub_pos.mpr gt') positive]

end
end SpinTwo.Tail
#print axioms SpinTwo.Tail.crossing
