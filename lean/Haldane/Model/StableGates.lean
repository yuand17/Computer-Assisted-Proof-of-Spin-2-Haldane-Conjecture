import Haldane.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Module

/-!
# The signed two-strand gate and the two-point symmetrizer

For two numbers A, B in the open upper half-plane, the imaginary part
of A B conj(A+B) is strictly positive. Each product in the local symbol
has the same A+B. This proves stability directly for every nonnegative
coefficient of the exchange term, including time zero.
-/

noncomputable section
namespace Haldane.Stable

open scoped ComplexConjugate

private theorem positive_product {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    0 < (a*b*conj (a+b)).im := by
  have he : (a*b*conj (a+b)).im =
      (a.re^2 + a.im^2)*b.im + (b.re^2 + b.im^2)*a.im := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im]
    ring
  rw [he]
  positivity

/-- A positive first summand and a nonnegative second summand with a common
sum of factors give a nonvanishing quadratic in the upper half-plane. -/
theorem quadratic_ne_zero {a b d e : ℂ} {c : ℝ}
    (ha : 0 < a.im) (hb : 0 < b.im) (hd : 0 < d.im) (he : 0 < e.im)
    (hs : a+b = d+e) (hc : 0 ≤ c) : a*b + (c:ℂ)*d*e ≠ 0 := by
  have h₁ := positive_product ha hb
  have h₂ := positive_product hd he
  rw [← hs] at h₂
  have hp : 0 < ((a*b + (c:ℂ)*d*e)*conj (a+b)).im := by
    rw [add_mul, mul_assoc (c:ℂ), mul_assoc (c:ℂ), Complex.add_im, Complex.mul_im (c:ℂ),
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact add_pos_of_pos_of_nonneg h₁ (mul_nonneg hc h₂.le)
  intro hn
  simp [hn] at hp

/-- Stability of the signed exchange symbol with its positive scalar removed. -/
theorem heat_gate_ne_zero {x y u v : ℂ} {c : ℝ}
    (hx : 0 < x.im) (hy : 0 < y.im) (hu : 0 < u.im) (hv : 0 < v.im)
    (hc : 0 ≤ c) :
    (x+u)*(y+v) + (c:ℂ)*(x+y)*(u+v) ≠ 0 :=
  quadratic_ne_zero (add_pos hx hu) (add_pos hy hv) (add_pos hx hy) (add_pos hu hv)
    (by ring) hc

/-- Stability of the symbol of the averaging projection on two strands. -/
theorem average_gate_ne_zero {x y u v : ℂ}
    (hx : 0 < x.im) (hy : 0 < y.im) (hu : 0 < u.im) (hv : 0 < v.im) :
    ((x+u)*(y+v)+(x+v)*(y+u))/2 ≠ 0 := by
  refine div_ne_zero ?_ (by norm_num)
  simpa only [Complex.ofReal_one, one_mul] using
    quadratic_ne_zero (a := x+u) (b := y+v) (d := x+v) (e := y+u)
      (add_pos hx hu) (add_pos hy hv) (add_pos hx hv) (add_pos hy hu)
      (by ring) (show (0:ℝ) ≤ 1 by norm_num)

open NormedSpace
open scoped Matrix.Norms.Operator

/-- For an idempotent only the constant coefficient differs from a scalar series. -/
theorem exp_projection {ι : Type*} [DecidableEq ι] [Fintype ι]
    (P : Matrix ι ι ℝ) (hP : IsIdempotentElem P) (t : ℝ) :
    exp (t • P) = 1 + (Real.exp t - 1) • P := by
  have hs := (hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) (t • P))
  have ht := ((hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) t)).smul_const P
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, smul_pow, IsIdempotentElem.pow_succ_eq _ hP, smul_smul, one_mul, one_smul] at hs
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, smul_eq_mul, one_mul] at ht
  rw [Real.exp_eq_exp_ℝ, add_comm, ← sub_eq_iff_eq_add]
  exact hs.unique ht

/-- The unnormalized two-strand singlet C satisfies C² = 2 C. This identity
alone determines the full operator exponential of the signed bond. -/
theorem signed_gate_exp {ι : Type*} [DecidableEq ι] [Fintype ι]
    (C : Matrix ι ι ℝ) (hC : C*C = (2:ℝ) • C) (t : ℝ) :
    exp ((-t) • ((1/4:ℝ) • (1 : Matrix ι ι ℝ) - (1/2:ℝ) • C)) =
      Real.exp (-t/4) • (1 + ((Real.exp t - 1)/2) • C) := by
  have hP : IsIdempotentElem ((1/2:ℝ) • C) := by
    unfold IsIdempotentElem
    rw [Matrix.smul_mul, Matrix.mul_smul, hC, smul_smul, smul_smul]
    norm_num
  have he : exp ((-t/4) • (1 : Matrix ι ι ℝ)) = Real.exp (-t/4) • (1 : Matrix ι ι ℝ) := by
    rw [exp_projection _ (by simp [IsIdempotentElem])]
    module
  rw [show (-t) • ((1/4:ℝ) • (1 : Matrix ι ι ℝ) - (1/2:ℝ) • C) =
      (-t/4) • (1 : Matrix ι ι ℝ) + t • ((1/2:ℝ) • C) by module,
    Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), he,
    exp_projection _ hP, Matrix.smul_mul, one_mul, smul_smul]
  congr 3
  ring

end Haldane.Stable
