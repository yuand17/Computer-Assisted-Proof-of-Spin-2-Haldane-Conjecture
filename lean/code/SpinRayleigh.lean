import SpinPrelude
import Mathlib.Analysis.Matrix.Spectrum

/-! The four-variable restriction in ORDER §1. Work directly with a
bivariate real specialization. This avoids assuming a Hessian signature
theorem or a square-root choice. -/

namespace SpinTwo.Order

/-- Upper-half-plane nonvanishing of Axy + Bx + Cy + D. -/
def StablePair (A B C D : ℝ) : Prop :=
  ∀ x y : ℂ, 0 < x.im → 0 < y.im →
    (A*x + C)*y + (B*x + D) ≠ 0

/-- Solve the bilinear equation at x=i. If AD>BC then the second
root lies in the open upper half plane. -/
theorem rayleigh {A B C D : ℝ} (stable : StablePair A B C D) :
    A*D ≤ B*C := by
  by_contra! h
  let w := (A : ℂ)*Complex.I + C
  let z := (B : ℂ)*Complex.I + D
  have wr : w.re = C := by simp [w]
  have wi : w.im = A := by simp [w]
  have zr : z.re = D := by simp [z]
  have zi : z.im = B := by simp [z]
  have hw : w ≠ 0 := by
    intro hz
    rw [hz] at wr wi
    simp at wr wi
    subst A; subst C
    simp at h
  have hp := Complex.normSq_pos.mpr hw
  have pos : 0 < (-(z/w)).im := by
    rw [Complex.neg_im, Complex.div_im, wr, wi, zr, zi, ← sub_div]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hp)
  apply stable Complex.I (-(z/w)) (by simp) pos
  change w * (-(z/w)) + z = 0
  rw [mul_neg, mul_div_cancel₀ _ hw, neg_add_cancel]

/-- With real specializations y_i = y, y_j = z, the other two
variables are the surviving strand variables x_i and x_j. -/
def ExchangeStable (u i s t c : ℝ) : Prop :=
  ∀ y z : ℝ, StablePair u (s*z+c*y) (t*y+c*z) (i*y*z)

/-- Squared form of ORDER (2). Here u and i are the upper and lower
occupation diagonals, s and t the adjacent diagonals and c the cross entry.
The case c=0 does not require dividing by c. -/
theorem minor_upper {u i s t c : ℝ}
    (hs : 0 < s) (hc : 0 ≤ c) (hprod : 0 ≤ u*i)
    (psd : 0 ≤ s*t-c^2) (stable : ExchangeStable u i s t c) :
    (s*t-c^2)^2 ≤ 4*(u*i)*(s*t) := by
  have discr : (s*t+c^2-u*i)^2 ≤ 4*(s*t)*c^2 := by
    rcases hc.eq_or_lt with eq | pos
    · subst c
      have a := rayleigh (stable 1 1)
      have b := rayleigh (stable 1 (-1))
      have e : s*t = u*i := by linarith
      rw [e]; simp
    · have h := rayleigh (stable (2*c*s) (-(s*t+c^2-u*i)))
      apply le_of_mul_le_mul_left _ (mul_pos pos hs)
      linarith only [h]
  have cross := mul_nonneg hprod psd
  linarith only [discr, cross, sq_nonneg (u*i)]

end SpinTwo.Order

#print axioms SpinTwo.Order.minor_upper
