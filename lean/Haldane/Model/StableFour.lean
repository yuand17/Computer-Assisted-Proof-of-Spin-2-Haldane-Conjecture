import Haldane.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# A four-variable test for adjacent occupation sets

Set x = i, perturb the two real inputs u,v into the upper half-plane,
and regard the quadratic symbol as affine in y. The location of its
possible zero gives the Rayleigh inequality. Clearing the denominator
before passing to the limit also handles a vanishing leading coefficient.
The discriminant of this real quadratic is the Hessian determinant in §2.
-/

noncomputable section
namespace Haldane.Stable
open Filter Topology Complex

/-- An affine slice that does not vanish above the real axis. -/
theorem affine_rayleigh {f g : ℂ}
    (h : ∀ y : ℂ, 0 < y.im → f + g * y ≠ 0) :
    0 ≤ f.im * g.re - f.re * g.im := by
  by_cases hg : g = 0
  · simp [hg]
  by_contra! hn
  have hp : 0 < (-f / g).im := by
    rw [div_im, neg_re, neg_im, ← sub_div]
    exact div_pos (by linarith) (normSq_pos.mpr hg)
  exact h _ hp (by rw [mul_div_cancel₀ _ hg, add_neg_cancel])

/-- The inequality is closed under arbitrary coefficient limits.
In particular, it remains valid for an identically zero limiting slice. -/
theorem rayleigh_limit {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℂ}
    {f₀ g₀ : ℂ} (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀))
    (h : ∀ᶠ a in l, ∀ y : ℂ, 0 < y.im → f a + g a * y ≠ 0) :
    0 ≤ f₀.im * g₀.re - f₀.re * g₀.im := by
  have him := (continuous_im.tendsto f₀).comp hf
  have hre := (continuous_re.tendsto f₀).comp hf
  have hgi := (continuous_im.tendsto g₀).comp hg
  have hgr := (continuous_re.tendsto g₀).comp hg
  exact ge_of_tendsto ((him.mul hgr).sub (hre.mul hgi))
    (h.mono fun _ ha => affine_rayleigh ha)

/-- The four-variable slice of the complemented symbol. -/
def four (U D S T c : ℝ) (x y u v : ℂ) : ℂ :=
  U*x*y + D*u*v + S*x*v + T*y*u + c*(x*u + y*v)

/-- A special case of the real Rayleigh inequality at all inputs u,v. -/
theorem four_rayleigh {U D S T c : ℝ}
    (h : ∀ x y u v : ℂ, 0 < x.im → 0 < y.im → 0 < u.im → 0 < v.im →
      four U D S T c x y u v ≠ 0) (u v : ℝ) :
    0 ≤ (S*v + c*u)*(T*u + c*v) - D*u*v*U := by
  let z (a t : ℝ) := (a : ℂ) + t * I
  let f (t : ℝ) : ℂ := D * z u t * z v t + S * I * z v t + c * (I * z u t)
  let g (t : ℝ) : ℂ := U * I + T * z u t + c * z v t
  have hf : Continuous f := by unfold f z; fun_prop
  have hg : Continuous g := by unfold g z; fun_prop
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y : ℂ, 0 < y.im → f t + g t * y ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change (0 : ℝ) < t at ht
    intro y hy
    have hz (r : ℝ) : 0 < (z r t).im := by simpa [z] using ht
    convert h I y (z u t) (z v t) (by simp) hy (hz _) (hz _) using 1
    unfold f g four
    ring
  have hp := rayleigh_limit (hf.continuousWithinAt.tendsto)
    (hg.continuousWithinAt.tendsto) he
  simpa [f, g, z, mul_re, mul_im] using hp

/-- At unrestricted real inputs x,y,u,v, the Rayleigh difference in x,y
reduces to the same expression because all the x,y terms cancel. -/
theorem four_rayleigh_full {U D S T c : ℝ}
    (h : ∀ x y u v : ℂ, 0 < x.im → 0 < y.im → 0 < u.im → 0 < v.im →
      four U D S T c x y u v ≠ 0) (x y u v : ℝ) :
    0 ≤ (U*y + S*v + c*u)*(U*x + T*u + c*v) -
      (U*x*y + D*u*v + S*x*v + T*y*u + c*(x*u + y*v))*U := by
  linarith only [four_rayleigh h u v]

/-- The Hessian determinant is the discriminant of the Rayleigh quadratic
at v = 1. This also covers constant and linear degeneracies. -/
theorem four_det_of_real_rayleigh {U D S T c : ℝ}
    (hr : ∀ u v : ℝ, 0 ≤ (S*v + c*u)*(T*u + c*v) - D*u*v*U) :
    (D*U - S*T - c^2)^2 - 4*(S*T)*c^2 ≤ 0 := by
  have hp : ∀ u : ℝ,
      0 ≤ (c*T) * (u*u) + (S*T + c^2 - D*U) * u + S*c :=
    fun u => by linarith only [hr u 1]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

/-- Coefficient form convenient when the affine slice is itself obtained
by projection and pointwise limits. Values at 0 and 1 determine it. -/
theorem four_det_of_rayleigh {U D S T c : ℝ}
    (h : ∀ u v : ℝ,
      0 ≤ (four U D S T c I 0 u v).im *
          (four U D S T c I 1 u v - four U D S T c I 0 u v).re -
          (four U D S T c I 0 u v).re *
          (four U D S T c I 1 u v - four U D S T c I 0 u v).im) :
    (D*U - S*T - c^2)^2 - 4*(S*T)*c^2 ≤ 0 := by
  apply four_det_of_real_rayleigh
  intro u v
  have hr := h u v
  simp [four, mul_re, mul_im] at hr
  linarith only [hr]

/-- Four-variable stability implies the required determinant sign.
No positivity or nondegeneracy assumption on individual entries is needed. -/
theorem four_det {U D S T c : ℝ}
    (h : ∀ x y u v : ℂ, 0 < x.im → 0 < y.im → 0 < u.im → 0 < v.im →
      four U D S T c x y u v ≠ 0) :
    (D*U - S*T - c^2)^2 - 4*(S*T)*c^2 ≤ 0 :=
  four_det_of_real_rayleigh (four_rayleigh h)

end Haldane.Stable
