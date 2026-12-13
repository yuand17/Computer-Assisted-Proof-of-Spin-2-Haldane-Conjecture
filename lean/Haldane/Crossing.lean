import Haldane.Moments
import Haldane.Corner

/-!
Changing only one axis of the trace rectangle. The old numerator is `a`.
The two old denominators are `b²` and `c²`. The powered list gives the
new numerator exactly, while power monotonicity bounds the new denominator.
-/
noncomputable section
namespace Haldane.Scaling

private theorem cross_ratios (d : Law) {a b c num den p j u g : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < den)
    (hj : 1 ≤ j) (h2 : j ≤ 2)
    (hp0 : 0 ≤ p) (hp : p ≤ a / b ^ 2) (hv : Cap d u g)
    (hbase : d.moment 2 = a / c ^ 2)
    (hnum : num = c ^ (2 * j) * d.moment (2 * j)) (hden : den ≤ b ^ j) :
    p ^ j * C u g j ≤ num / den ^ 2 := by
  have hj0 : 0 ≤ j := by linarith
  have hpos := d.moment_pos (s := 2 * j) (by linarith)
  have hpos2 := d.moment_pos (s := 2) (by norm_num)
  have hn : 0 ≤ num := by rw [hnum]; positivity
  have hbpow : (b ^ j) ^ 2 = (b ^ 2) ^ j := by
    rw [← Real.rpow_two (b ^ j), ← Real.rpow_mul hb.le, mul_comm j,
      Real.rpow_mul hb.le, Real.rpow_two]
  have hcpow : c ^ (2 * j) = (c ^ 2) ^ j := by
    rw [Real.rpow_mul hc.le, Real.rpow_two]
  calc
    p ^ j * C u g j ≤ p ^ j * (d.moment (2 * j) / d.moment 2 ^ j) :=
      mul_le_mul_of_nonneg_left (moment_bounds d hv hj h2).1 (by positivity)
    _ ≤ (a / b ^ 2) ^ j * (d.moment (2 * j) / d.moment 2 ^ j) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp0 hp hj0) (by positivity)
    _ = num / (b ^ j) ^ 2 := by
      rw [hbase, hnum, hbpow, hcpow, Real.div_rpow ha.le (sq_nonneg b),
        Real.div_rpow ha.le (sq_nonneg c)]
      field_simp
    _ ≤ num / den ^ 2 :=
      div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_left₀ hd.le hden 2)

variable {D : Data} (H : Scaling D)
include H

/-- Widening applies at every even physical length `L` in the interval.
No partition function at width `L / 2` occurs. -/
theorem width_cross {w L : ℕ} {B p s u g j : ℝ}
    (hw : RingSize w) (hL : RingSize L) (hB : 0 < B) (hj : 1 ≤ j) (h2 : j ≤ 2)
    (he : (L : ℝ) = 2 * j * (w : ℝ))
    (hp0 : 0 ≤ p) (hp : p ≤ D.T (2*w) B) (hs : s ≤ D.S w B)
    (v : Valid s 1 u g) : p ^ j * C u g j ≤ D.T L B := by
  have hB2 : 0 < 2 * B := by positivity
  have hbase := H.space_two hw hB
  let d := H.space w (2 * B) hw hB2
  have hv : Cap d u g := v.cap d (hs.trans hbase.ge)
    (fun i => by rw [one_mul]; exact d.head i)
  have hnum := H.scale_space hw hL hB2 (by linarith : 1 ≤ 2 * j) he
  have hden := H.space_le hw.twice hL hB hj (by push_cast; rw [he]; ring)
  exact cross_ratios d (H.pos hw.twice hB2) (H.pos hw.twice hB) (H.pos hw hB2)
    (H.pos hL hB) hj h2 hp0 hp hv hbase hnum hden

/-- Dilating time uses the thermal cap at the old width. -/
theorem time_cross {w : ℕ} {B p s u g j : ℝ}
    (hw : RingSize w) (hB : 0 < B) (hj : 1 ≤ j) (h2 : j ≤ 2)
    (hs0 : 0 ≤ s) (hp : p ≤ D.T (2*w) B) (hs : s ≤ D.S w B)
    (v : Valid p (Real.exp (-B * D.gap (2*w))) u g) : s ^ j * C u g j ≤ D.S w (j*B) := by
  have hB2 : 0 < 2 * B := by positivity
  have hj0 : 0 < j := by linarith
  have hbase := H.time_two hw.twice hB
  let d := H.time (2 * w) B hw.twice hB
  have hv : Cap d u g := v.cap d (hp.trans hbase.ge) (H.excited hw.twice hB)
  have hnum := H.scale_time hw.twice hB (by linarith : 1 ≤ 2 * j)
  rw [mul_assoc] at hnum
  have hden := H.time_le hw hB2 hj
  rw [show j * (2 * B) = 2 * (j * B) by ring] at hden
  exact cross_ratios d (H.pos hw.twice hB2) (H.pos hw hB2) (H.pos hw.twice hB)
    (H.pos hw (by positivity : 0 < 2 * (j * B))) hj h2 hs0 hs hv hbase hnum hden

end Haldane.Scaling
