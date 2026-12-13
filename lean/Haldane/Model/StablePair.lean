import Haldane.Model.StableProduct
import Mathlib.Topology.Instances.Matrix

/-!
# Homogeneous coordinates for stable strand symbols

An interior pair `(u,v)` has `v/u` in the upper half-plane. We include
the projective boundary, in particular the points `(1,0)` and `(0,1)`.
This allows coefficient selection without a zero-free convergence theorem.
-/
noncomputable section
namespace Haldane.Stable
open Complex

def Interior (p : ℂ × ℂ) : Prop := 0 < (p.2 * star p.1).im

def ClosedPair (p : ℂ × ℂ) : Prop := 0 ≤ (p.2 * star p.1).im ∧ p ≠ 0

theorem Interior.fst_ne {p : ℂ × ℂ} (hp : Interior p) : p.1 ≠ 0 := by
  intro e
  simp [Interior, e] at hp

theorem Interior.im_div {p : ℂ × ℂ} (hp : Interior p) : 0 < (p.2 / p.1).im := by
  rw [div_im, ← sub_div]
  apply div_pos _ (normSq_pos.mpr hp.fst_ne)
  simpa only [Interior, mul_im, star_def, conj_im, conj_re, mul_neg, sub_eq_add_neg, add_comm]
    using hp

theorem ClosedPair.one {z : ℂ} (hz : 0 ≤ z.im) : ClosedPair (1,z) := by
  simp [ClosedPair, hz]

theorem ClosedPair.infinity : ClosedPair (0,1) := by simp [ClosedPair]

def smooth (ε : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 - I * ε * p.2, p.2 + I * ε * p.1)

theorem smooth_interior {ε : ℝ} (he : 0 < ε) {p : ℂ × ℂ} (hp : ClosedPair p) :
    Interior (smooth ε p) := by
  have h : 0 < normSq p.1 + normSq p.2 := by
    by_cases h₀ : p.1 = 0
    · have h₁ : p.2 ≠ 0 := fun e => hp.2 (Prod.ext h₀ e)
      exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr h₁)
    · exact add_pos_of_pos_of_nonneg (normSq_pos.mpr h₀) (normSq_nonneg _)
  have hr := add_pos_of_nonneg_of_pos
    (mul_nonneg (show 0 ≤ 1 + ε^2 by positivity) hp.1) (mul_pos he h)
  unfold Interior
  refine hr.trans_eq ?_
  simp only [smooth, normSq_apply, mul_im, mul_re, sub_im, sub_re, star_def, conj_re, conj_im,
    add_im, add_re, I_im, I_re, ofReal_im, ofReal_re]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Strict (D : Matrix (Finset ι) (Finset ι) ℂ) : Prop :=
  ∀ x y, (∀ i, ClosedPair (x i)) → (∀ i, ClosedPair (y i)) → symbol D x y ≠ 0

def IsStable (D : Matrix (Finset ι) (Finset ι) ℂ) : Prop :=
  D ∈ closure {M : Matrix (Finset ι) (Finset ι) ℂ | Strict M}

end Haldane.Stable
