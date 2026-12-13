import Haldane.Model.TurnedSeries
import Mathlib.Analysis.Matrix.Normed

/-! The turned matrix exponential, summed entrywise before passing to the quadratic form. -/
open Matrix NormedSpace
open scoped Kronecker

namespace Haldane.Model.Turned

variable {d : Type} [Fintype d] [DecidableEq d]

open scoped Matrix.Norms.Operator in
theorem turn_entry_hasSum (M : Matrix (d × d) (d × d) ℝ) (t : ℝ) (i j : d × d) :
    HasSum (fun k : ℕ => (↑k.factorial : ℝ)⁻¹ * t^k * turn (M^k) i j)
      (turn (exp (t • M)) i j) := by
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • M)).map
    (entryAddMonoidHom ℝ (i.1,j.1) (i.2,j.2))
    (continuous_id.matrix_elem (i.1,j.1) (i.2,j.2))
  apply hs.congr_fun
  intro k
  change _ = ((↑k.factorial : ℝ)⁻¹ • (t • M)^k) (i.1,j.1) (i.2,j.2)
  rw [smul_pow, smul_smul, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem turn_hasSum (gen : Fin 3 → Matrix d d ℝ) (w : Fin 3 → ℝ) (t : ℝ) (x : d × d → ℝ) :
    HasSum (fun k : ℕ => (↑k.factorial : ℝ)⁻¹ * t^k *
       (x ⬝ᵥ (turn ((∑ i, w i • (gen i ⊗ₖ gen i)) ^ k) *ᵥ x)))
      (x ⬝ᵥ (turn (exp (t • (∑ i, w i • (gen i ⊗ₖ gen i)))) *ᵥ x)) := by
  let M := ∑ i, w i • (gen i ⊗ₖ gen i)
  have h (i : d × d) := (hasSum_sum (s := Finset.univ)
    (fun j _ => (turn_entry_hasSum M t i j).mul_right (x j))).mul_left (x i)
  have hs := hasSum_sum (s := Finset.univ) (fun i _ => h i)
  apply hs.congr_fun
  intro k
  simp only [dotProduct, mulVec, Finset.mul_sum, M]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem turn_exp_hermitian (gen : Fin 3 → Matrix d d ℝ) (w : Fin 3 → ℝ) (t : ℝ) :
    (turn (exp (t • (∑ i, w i • (gen i ⊗ₖ gen i))))).IsHermitian := by
  let M := ∑ i, w i • (gen i ⊗ₖ gen i)
  rw [Matrix.IsHermitian]
  ext i j
  rw [conjTranspose_apply, star_trivial]
  refine (turn_entry_hasSum M t j i).unique ?_
  apply (turn_entry_hasSum M t i j).congr_fun
  intro k
  have h := congrArg (fun A => A i j) (turn_symmetric gen w k).eq
  simp only [conjTranspose_apply, star_trivial] at h
  exact congrArg ((↑k.factorial : ℝ)⁻¹ * t^k * ·) h

end Haldane.Model.Turned
