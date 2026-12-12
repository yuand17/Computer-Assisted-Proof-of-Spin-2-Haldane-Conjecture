import SpinGate
import SpinRayleigh

/-! Strict upper-half-plane stability of the elementary heat and swap
symbols, without a general polynomial stability theorem. -/
namespace SpinTwo.Gate

theorem lorentz {A B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) (x y z : ℂ)
    (positive : B*y.im^2+C*z.im^2 < A*x.im^2) :
    (A : ℂ)*x^2 ≠ (B : ℂ)*y^2 + (C : ℂ)*z^2 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im] at hr hi
  have first : B*y.re^2+C*z.re^2 < A*x.re^2 := by linarith only [hr,positive]
  have mix : A*x.re*x.im = B*y.re*y.im+C*z.re*z.im := by linarith only [hi]
  have q : (B*y.re*y.im+C*z.re*z.im)^2 ≤
      (B*y.re^2+C*z.re^2)*(B*y.im^2+C*z.im^2) := by
    linarith only [mul_nonneg (mul_nonneg hb hc) (sq_nonneg (y.re*z.im-z.re*y.im))]
  have f0 : 0 ≤ B*y.re^2+C*z.re^2 := by positivity
  have g0 : 0 < A*x.im^2 := lt_of_le_of_lt (by positivity) positive
  have bad : (A*x.re*x.im)^2 < (A*x.re^2)*(A*x.im^2) := by
    rw [mix]
    exact q.trans_lt ((mul_le_mul_of_nonneg_left positive.le f0).trans_lt
      (mul_lt_mul_of_pos_right first g0))
  linarith only [bad]

/-- The signed elementary heat symbol for every coefficient c ≥ 0. -/
theorem heat_stable (x y u v : ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hx : 0 < x.im) (hy : 0 < y.im) (hu : 0 < u.im) (hv : 0 < v.im) :
    (x+u)*(y+v) + (c : ℂ)*(x+y)*(u+v) ≠ 0 := by
  have pos : 0 < 4*((x.im+u.im)*(y.im+v.im)+c*(x.im+y.im)*(u.im+v.im)) :=
    by positivity
  have bound : 1*(x-y+u-v).im^2 + c*(x+y-u-v).im^2 <
      (1+c)*(x+y+u+v).im^2 := by
    simp only [Complex.add_im, Complex.sub_im]
    linarith only [heat_form x.im y.im u.im v.im c, pos]
  intro h
  apply lorentz zero_le_one hc _ _ _ bound
  push_cast
  have eq := heat_form x y u v (c : ℂ)
  rw [h] at eq
  linear_combination -eq

/-- The on-site projection symbol. The harmless scalar factor 1/2 is omitted. -/
theorem swap_stable (x y u v : ℂ)
    (hx : 0 < x.im) (hy : 0 < y.im) (hu : 0 < u.im) (hv : 0 < v.im) :
    (x+u)*(y+v)+(x+v)*(y+u) ≠ 0 := by
  have pos : 0 < 4*((x.im+u.im)*(y.im+v.im)+(x.im+v.im)*(y.im+u.im)) :=
    by positivity
  have bound : 1*(x-y+u-v).im^2 + 1*(x-y-u+v).im^2 <
      2*(x+y+u+v).im^2 := by
    simp only [Complex.add_im, Complex.sub_im]
    linarith only [swap_form x.im y.im u.im v.im, pos]
  intro h
  apply lorentz zero_le_one zero_le_one _ _ _ bound
  push_cast
  have eq := swap_form x y u v
  rw [h] at eq
  linear_combination -eq

end SpinTwo.Gate
#print axioms SpinTwo.Gate.heat_stable
#print axioms SpinTwo.Gate.swap_stable
