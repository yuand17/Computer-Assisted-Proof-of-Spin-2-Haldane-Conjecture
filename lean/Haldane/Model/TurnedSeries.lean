import CertifiedGaps.Transfer.MatrixProduct

/-!
# Ordered words in the turned heat kernel

The two tensor factors use the same ordered word. This produces a
square in the quadratic form after reshuffling the indices.
-/
open Matrix CertifiedGaps
open scoped Kronecker

namespace Haldane.Model.Turned

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Expand the k-th power before reshuffling. The empty word is
included at order zero and the generators need not commute. -/
theorem square_power (gen : Fin 3 → Matrix d d ℝ) (w : Fin 3 → ℝ) (k : ℕ) :
    (∑ i, w i • (gen i ⊗ₖ gen i)) ^ k =
      ∑ f : Fin k → Fin 3, (∏ i, w (f i)) •
        ((List.ofFn fun i ↦ gen (f i)).prod ⊗ₖ (List.ofFn fun i ↦ gen (f i)).prod) := by
  have h := list_prod_ofFn_sum k (fun _ i ↦ w i • (gen i ⊗ₖ gen i))
  rw [List.ofFn_const, List.prod_replicate] at h
  refine h.trans (Finset.sum_congr rfl fun f _ ↦ ?_)
  rw [list_prod_ofFn_smul, list_prod_ofFn_kronecker]

/-- Group the two left indices into the row of the turned matrix. -/
def turn (A : Matrix (d × d) (d × d) ℝ) : Matrix (d × d) (d × d) ℝ :=
  Matrix.of fun i j ↦ A (i.1,j.1) (i.2,j.2)

private theorem turn_outer (gen : Fin 3 → Matrix d d ℝ) (w : Fin 3 → ℝ) (k : ℕ) :
    turn ((∑ i, w i • (gen i ⊗ₖ gen i)) ^ k) =
      ∑ f : Fin k → Fin 3, (∏ i, w (f i)) •
        vecMulVec (fun p : d × d => (List.ofFn fun i => gen (f i)).prod p.1 p.2)
          (fun p : d × d => (List.ofFn fun i => gen (f i)).prod p.1 p.2) := by
  rw [square_power]
  ext i j
  simp only [turn, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, kroneckerMap_apply]

theorem turn_quadratic (gen : Fin 3 → Matrix d d ℝ) (w : Fin 3 → ℝ) (k : ℕ)
    (x : d × d → ℝ) :
    x ⬝ᵥ (turn ((∑ i, w i • (gen i ⊗ₖ gen i)) ^ k) *ᵥ x) =
      ∑ f : Fin k → Fin 3, (∏ i, w (f i)) *
        (x ⬝ᵥ (fun p => (List.ofFn fun i => gen (f i)).prod p.1 p.2))^2 := by
  rw [turn_outer, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec,
    dotProduct_smul, dotProduct_comm x, sq]
  rfl

theorem turn_symmetric (gen : Fin 3 → Matrix d d ℝ) (w : Fin 3 → ℝ) (k : ℕ) :
    (turn ((∑ i, w i • (gen i ⊗ₖ gen i)) ^ k)).IsHermitian := by
  rw [turn_outer, Matrix.IsHermitian]
  ext i j
  simp only [conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, star_trivial]
  exact Finset.sum_congr rfl fun f _ ↦ congrArg (_ • ·) (mul_comm _ _)

end Haldane.Model.Turned
