import Haldane.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed

/-!
# Heat-kernel support from finite paths

For an entrywise nonnegative matrix, a single positive path suffices at any
strictly positive time. If all powers vanish in the chosen entry, the
exponential vanishes there too, without any positivity assumption.
-/

namespace Haldane.Model
open Matrix NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {x y : ι} {t : ℝ}

open scoped Matrix.Norms.Operator in
private theorem entry_series (M : Matrix ι ι ℝ) (t : ℝ) (x y : ι) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (t^k * (M^k) x y))
      (exp (t • M) x y) := by
  have h := exp_series_hasSum_exp' (𝕂 := ℝ) (t • M)
  have hc : Continuous (entryAddMonoidHom ℝ x y) := continuous_id.matrix_elem x y
  simpa only [Function.comp_def, entryAddMonoidHom_apply, smul_pow, Matrix.smul_apply,
    smul_eq_mul] using! h.map (entryAddMonoidHom ℝ x y) hc

theorem pow_entry_nonneg (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) : ∀ i j, 0 ≤ (M^k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (ih i a) (hM a j)

theorem exp_entry_pos (hM : ∀ i j, 0 ≤ M i j) (ht : 0 < t) {k : ℕ}
    (h : 0 < (M^k) x y) : 0 < exp (t • M) x y := by
  have hle := sum_le_hasSum ({k} : Finset ℕ)
    (fun j _ => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg ht.le j) (pow_entry_nonneg hM j x y))) (entry_series M t x y)
  rw [Finset.sum_singleton] at hle
  exact lt_of_lt_of_le (by positivity) hle

theorem exp_entry_zero (t : ℝ) (hz : ∀ k : ℕ, (M^k) x y = 0) :
    exp (t • M) x y = 0 := by
  have hs := entry_series M t x y
  simp only [hz, mul_zero] at hs
  exact hs.unique hasSum_zero

/-- Subtracting the matrix from a scalar multiple of the identity
only changes the corresponding heat operator by a positive scalar. -/
theorem shifted_exp (t c : ℝ) (M : Matrix ι ι ℝ) :
    exp ((-t) • M) = Real.exp (-(t*c)) • exp (t • (c • (1 : Matrix ι ι ℝ) - M)) := by
  have hs : (-t) • M = (-(t*c)) • (1 : Matrix ι ι ℝ) +
      t • (c • (1 : Matrix ι ι ℝ) - M) := by
    rw [smul_sub, smul_smul, neg_smul, neg_smul, ← add_sub_assoc, neg_add_cancel, zero_sub]
  have he (z : ℝ) : exp (z • (1 : Matrix ι ι ℝ)) = Real.exp z • (1 : Matrix ι ι ℝ) := by
    rw [smul_one_eq_diagonal, smul_one_eq_diagonal, Matrix.exp_diagonal,
      Pi.exp_def, Real.exp_eq_exp_ℝ]
  rw [hs, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), he,
    Matrix.smul_mul, Matrix.one_mul]

end Haldane.Model
