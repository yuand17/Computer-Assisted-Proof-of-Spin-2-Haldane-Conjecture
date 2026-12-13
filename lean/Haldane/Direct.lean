import Haldane.Corner
import Haldane.Moments

/-!
# Purity of a powered list and recovery of the physical gap

On the axis being scaled, both powers of the original partition function
cancel. Thus the relevant estimate is the second ratio of `moment_bounds`.
The last theorem uses the physical first excited weight at the actual ring
length, irrespective of whether its half length is even.
-/

namespace Haldane.Scaling

open Real

private theorem direct_cancel {a x y j : ℝ} (ha : 0 < a) :
    a ^ (2 * j) * y / (a ^ j * x) ^ 2 = y / x ^ 2 := by
  rw [mul_comm (2 : ℝ) j, rpow_mul ha.le, rpow_two, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (rpow_pos_of_pos ha j).ne')

variable {D : Data} (H : Scaling D)
include H

/-- Spatial purity after scaling the width alone. -/
theorem width_direct {w W : ℕ} {B s u g j : ℝ} (hw : RingSize w) (hW : RingSize W)
    (hB : 0 < B) (hj : 1 ≤ j) (h2 : j ≤ 2) (he : (W : ℝ) = j * (w : ℝ))
    (hs : s ≤ D.S w B) (v : Valid s 1 u g) : A u g j ≤ D.S W B := by
  have ht : 0 < 2 * B := by positivity
  let d := H.space w (2 * B) hw ht
  have hcap : Cap d u g := v.cap d (hs.trans_eq (H.space_two hw hB).symm)
    (fun i => by rw [one_mul]; exact d.head i)
  have hdouble : ((2 * W : ℕ) : ℝ) = 2 * j * (w : ℝ) := by
    push_cast
    rw [he, mul_assoc]
  refine (moment_bounds d hcap hj h2).2.trans_eq ?_
  rw [Data.S, H.scale_space hw hW.twice ht (by linarith : 1 ≤ 2 * j) hdouble,
    H.scale_space hw hW ht hj he, direct_cancel (H.pos hw ht)]

/-- Thermal purity after scaling the time alone. The cap is computed at the
current width and the original time. -/
theorem time_direct {w : ℕ} {B p u g j : ℝ} (hw : RingSize w) (hB : 0 < B)
    (hj : 1 ≤ j) (h2 : j ≤ 2) (hp : p ≤ D.T (2 * w) B)
    (v : Valid p (exp (-B * D.gap (2*w))) u g) : A u g j ≤ D.T (2 * w) (j * B) := by
  let d := H.time (2 * w) B hw.twice hB
  have hcap : Cap d u g := v.cap d (hp.trans_eq (H.time_two hw.twice hB).symm)
    (H.excited hw.twice hB)
  refine (moment_bounds d hcap hj h2).2.trans_eq ?_
  rw [Data.T, ← mul_assoc (2 : ℝ) j, H.scale_time hw.twice hB (by linarith : 1 ≤ 2 * j),
    H.scale_time hw.twice hB hj, direct_cancel (H.pos hw.twice hB)]

/-- The purity bound forces three times the first excited weight to be at
most `q` times the ground weight. -/
theorem gap_of_purity {n : ℕ} {B q : ℝ} (hn : RingSize n)
    (hB : 0 < B) (hq : 0 < q) (hq3 : q < 3) (hp : P q ≤ D.T n B) :
    log (3 / q) ≤ B * D.gap n := by
  let d := H.time n B hn hB
  have hx := d.head_of_purity hq.le hq3 (hp.trans_eq (H.time_two hn hB).symm)
  obtain ⟨i, hi⟩ := H.first hn hB
  have ht := d.triple i
  rw [show d.b i = exp (-B * D.gap n) * d.x from hi] at ht
  have h : 3 * exp (-B * D.gap n) ≤ q := by
    apply (mul_le_mul_iff_left₀ d.xpos).mp
    linarith only [hx, ht]
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm q] at h
  rw [log_le_iff_le_exp (by positivity), div_le_iff₀ hq]
  exact h

end Haldane.Scaling
