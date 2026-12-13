import Haldane.Axes

/-! Damping of the excited thermal weights and the pressure bound.
In the latter estimate the ground deficit is replaced by its upper
bound only after both terms have nonnegative coefficients. -/
noncomputable section
namespace Haldane.Axes
open Real

/-- Taking a power damps all weights relative to the ground by at least
the corresponding power of their common ratio bound. -/
private theorem excess (d : Law) {j g : ℝ} (hj : 1 ≤ j) (hg : 0 ≤ g)
    (h : ∀ i, d.b i ≤ g * d.x) :
    d.moment j / d.x ^ j - 1 ≤ g ^ (j - 1) * (1 / d.x - 1) := by
  have hx := d.xpos
  have hxj := Real.rpow_pos_of_pos hx j
  have tail : (∑' i, d.b i ^ j) ≤ (g * d.x) ^ (j - 1) * (1 - d.x) := by
    refine hasSum_le ?_ (d.summable_pow hj).hasSum (d.total.mul_left _)
    intro i
    calc
      d.b i ^ j = d.b i ^ (j - 1) * d.b i := by
        rw [← Real.rpow_add_one' (d.nonneg i) (by linarith : j - 1 + 1 ≠ 0), sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (d.nonneg i) (h i) (sub_nonneg.mpr hj)) (d.nonneg i)
  calc
    d.moment j / d.x ^ j - 1 = (∑' i, d.b i ^ j) / d.x ^ j := by
      unfold Law.moment
      field_simp
      ring
    _ ≤ (g * d.x) ^ (j - 1) * (1 - d.x) / d.x ^ j :=
      div_le_div_of_nonneg_right tail hxj.le
    _ = _ := by
      rw [Real.mul_rpow hg hx.le, Real.rpow_sub_one hx.ne']
      field_simp

variable {D : Data} (H : Axes D)
include H

theorem ground_le {n : ℕ} {t : ℝ} (hn : RingSize n) (ht : 0 < t) :
    exp (t * D.a n) ≤ D.F n t := by
  have hx := (H.time n t hn ht).x_le_one
  rwa [H.ground hn ht, div_le_iff₀ (H.pos hn ht), one_mul] at hx

theorem damping {n : ℕ} {u t : ℝ} (hn : RingSize n) (hu : 0 < u) (ht : u ≤ t) :
    D.F n t / exp (t * D.a n) - 1 ≤
      exp (-2 * (t - u) / (n : ℝ)) * (D.F n u / exp (u * D.a n) - 1) := by
  let j := t / u
  let d := H.time n u hn hu
  have hj : 1 ≤ j := (one_le_div hu).mpr ht
  have hjt : j * u = t := div_mul_cancel₀ _ hu.ne'
  have hx : d.x = exp (u * D.a n) / D.F n u := H.ground hn hu
  have hF := H.pos hn hu
  have hFu : D.F n u / exp (u * D.a n) = 1 / d.x := by rw [hx, one_div, inv_div]
  have hFt : D.F n t / exp (t * D.a n) = d.moment j / d.x ^ j := by
    have h₁ : (u * D.a n) * j = t * D.a n := by rw [← hjt]; ring
    have h₂ : D.F n t = D.F n u ^ j * d.moment j := hjt ▸ H.scale_time hn hu hj
    rw [h₂, hx, Real.div_rpow (exp_pos _).le hF.le, ← Real.exp_mul, h₁]
    field_simp
  have hcap (i : ℕ) : d.b i ≤ exp (-u * (2 / (n : ℝ))) * d.x :=
    (H.excited hn hu i).trans <| mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr <| mul_le_mul_of_nonpos_left (H.floor hn) (by linarith)) d.xpos.le
  rw [hFt, hFu]
  apply (excess d hj (exp_pos _).le hcap).trans
  rw [← Real.exp_mul, show -u * (2 / (n : ℝ)) * (j - 1) = -2 * (t - u) / (n : ℝ) by
    rw [← hjt]; ring]

theorem pressure {n : ℕ} {u t W d : ℝ} (hn : RingSize n) (hu : 0 < u) (ht : u ≤ t)
    (hw : D.F n u ≤ W) (ha : D.a n ≤ d) :
    D.F n t ≤ exp (t * d) *
      (1 + (W * exp (-u * d) - 1) * exp (-2 * (t - u) / (n : ℝ))) := by
  let c := exp (-2 * (t - u) / (n : ℝ))
  have hc : 0 < c := exp_pos _
  have hc₁ : 0 ≤ 1 - c := sub_nonneg.mpr <| Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr ht)) hn.pos.le
  have h := (div_le_iff₀ (exp_pos _)).mp (sub_le_iff_le_add.mp (H.damping hn hu ht))
  calc
    D.F n t ≤ (c * (D.F n u / exp (u * D.a n) - 1) + 1) * exp (t * D.a n) := h
    _ = (1 - c) * exp (t * D.a n) + c * D.F n u * exp ((t - u) * D.a n) := by
      rw [sub_mul t, Real.exp_sub]
      ring
    _ ≤ (1 - c) * exp (t * d) + c * W * exp ((t - u) * d) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (hu.le.trans ht))) hc₁)
        (mul_le_mul (mul_le_mul_of_nonneg_left hw hc.le)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht)))
          (exp_pos _).le (mul_nonneg hc.le ((H.pos hn hu).le.trans hw)))
    _ = _ := by
      rw [show (t - u) * d = t * d + -u * d by ring, Real.exp_add]
      unfold c
      ring

end Haldane.Axes
