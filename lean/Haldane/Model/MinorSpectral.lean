import Haldane.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Real symmetric heat blocks

Choose a real orthogonal eigenbasis in descending energy order. The same
ordered eigenvalues occur for the complexification, with full multiplicity.
-/

noncomputable section
namespace Haldane.Model.Minor
open Matrix NormedSpace

variable {α : Type} [Fintype α] [DecidableEq α] {H : Matrix α α ℝ}
variable (hH : H.IsHermitian)

private def enum (α : Type) [Fintype α] : Fin (Fintype.card α) ≃ α :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

/-- The eigenvectors, indexed to match `eigenvalues₀`. -/
def orth : Matrix α (Fin (Fintype.card α)) ℝ :=
  (hH.eigenvectorUnitary : Matrix α α ℝ).submatrix id (enum α)

theorem orth_left : (orth hH)ᵀ * orth hH = 1 := by
  let U : Matrix α α ℝ := hH.eigenvectorUnitary
  have hu : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  change Uᵀ.submatrix (enum α) id * U.submatrix id (enum α) = _
  rw [← submatrix_mul _ _ _ id _ Function.bijective_id, hu]
  ext i j
  simp [submatrix_apply, one_apply]

theorem orth_right : orth hH * (orth hH)ᵀ = 1 := by
  let U : Matrix α α ℝ := hH.eigenvectorUnitary
  have hu : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self _
  change U.submatrix id (enum α) * Uᵀ.submatrix (enum α) id = _
  rw [submatrix_mul_equiv _ _ _ (enum α) _, hu]
  rfl

omit [Fintype α] [DecidableEq α] in
include hH in
theorem complex_hermitian : (H.map Complex.ofReal).IsHermitian :=
  hH.map _ (by intro x; simp)

theorem complex_eigenvalues : (complex_hermitian hH).eigenvalues₀ = hH.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← (complex_hermitian hH).sort_roots_charpoly_eq_eigenvalues₀,
    ← hH.sort_roots_charpoly_eq_eigenvalues₀]
  rw [show H.map Complex.ofReal = H.map Complex.ofRealHom by rfl, charpoly_map,
    hH.splits_charpoly.roots_map, Multiset.map_map]
  rfl

theorem orth_eigenvector (j : Fin (Fintype.card α)) :
    H *ᵥ (fun i => orth hH i j) = hH.eigenvalues₀ j • (fun i => orth hH i j) := by
  have hl : hH.eigenvalues (enum α j) = hH.eigenvalues₀ j := by
    unfold IsHermitian.eigenvalues enum
    rw [Equiv.symm_apply_apply]
  rw [← hl]
  exact hH.mulVec_eigenvectorBasis _

private theorem exp_decomp (c : ℝ) :
    exp (c • H) = (hH.eigenvectorUnitary : Matrix α α ℝ) *
      diagonal (fun i => Real.exp (c * hH.eigenvalues i)) *
      (hH.eigenvectorUnitary : Matrix α α ℝ)ᵀ := by
  let U : Matrix α α ℝ := hH.eigenvectorUnitary
  have hu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hi : U⁻¹ = star U := inv_eq_left_inv hu
  have hunit : IsUnit U := (isUnit_iff_isUnit_det U).mpr (isUnit_det_of_left_inverse hu)
  have hdiag : c • H = U * diagonal (fun i => c * hH.eigenvalues i) * U⁻¹ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, hi, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    rfl
  rw [hdiag, Matrix.exp_conj _ _ hunit, exp_diagonal, hi, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  congr 2
  ext i j
  simp [Pi.exp_def, Real.exp_eq_exp_ℝ]

/-- Heat-kernel entries in the real orthogonal basis, including r = 0. -/
theorem heat_entry (r : ℕ) (x y : α) :
    exp ((-(r : ℝ)) • H) x y =
      ∑ i, Real.exp (-hH.eigenvalues₀ i) ^ r * orth hH x i * orth hH y i := by
  rw [exp_decomp hH, Matrix.mul_apply]
  symm
  refine Fintype.sum_equiv (enum α) _ _ fun i => ?_
  have hl : hH.eigenvalues (enum α i) = hH.eigenvalues₀ i := by
    unfold IsHermitian.eigenvalues enum
    rw [Equiv.symm_apply_apply]
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, hl, ← Real.exp_nat_mul, mul_neg, neg_mul]
  unfold orth
  simp only [submatrix_apply, id_eq]
  ring

end Haldane.Model.Minor
