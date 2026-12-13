import Haldane.Crossing
import Haldane.Monotone

/-! Coverage between successive widths and the thermal cap after widening. -/
namespace Haldane.Scaling

/-- The lower bound from the right endpoint of a step applies to every
even physical length in the interval, including those with odd half length. -/
theorem interpolate {D : Data} (H : Scaling D) {w W L : ℕ} {B p s u g j : ℝ}
    (hw : RingSize w) (hW : RingSize W) (hL : RingSize L) (hB : 0 < B)
    (hj : 1 ≤ j) (hj2 : j ≤ 2) (he : (W : ℝ) = j * (w : ℝ))
    (hlo : 2 * w ≤ L) (hhi : L ≤ 2 * W)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≤ D.T (2 * w) B) (hs : s ≤ D.S w B)
    (v : Valid s 1 u g) : p ^ j * C u g j ≤ D.T L B := by
  have hw₀ := hw.pos
  have hW₀ := hW.pos
  let k := (L : ℝ) / (2 * W) * j
  have hkj : k ≤ j := mul_le_of_le_one_left (zero_le_one.trans hj)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hhi))
  have hke : (L : ℝ) = 2 * k * (w : ℝ) := by
    unfold k
    rw [mul_assoc _ _ (w : ℝ), mul_assoc _ j, ← he]
    field_simp
  have hk : 1 ≤ k := by
    have h : 2 * (w : ℝ) ≤ L := by exact_mod_cast hlo
    rw [hke] at h
    apply le_of_mul_le_mul_right _ hw₀
    linarith only [h]
  have hu := v.1
  have hg := v.2.1
  refine le_trans ?_ (H.width_cross hw hL hB hk (hkj.trans hj2) hke hp0 hp hs v)
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge' hp0 hp1 (zero_le_one.trans hk) hkj)
    (C_antitone_exponent hu hg v.2.2.1 hkj) (by unfold C; positivity) (by positivity)

end Haldane.Scaling
