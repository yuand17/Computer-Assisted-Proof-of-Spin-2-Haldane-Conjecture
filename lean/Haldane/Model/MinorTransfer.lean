import Haldane.Model.MinorSpectral
import Mathlib.Analysis.Matrix.Order

/-! Symmetrization of the two transfer layers and its real spectral basis. -/
noncomputable section
namespace Haldane.Model.Minor
open Matrix
open scoped MatrixOrder
variable {α : Type} [Fintype α] [DecidableEq α]

def transfer (A B : Matrix α α ℝ) := CFC.sqrt A * B * CFC.sqrt A

variable {A B : Matrix α α ℝ}

theorem transfer_pos (hA : A.PosDef) (hB : B.PosDef) : (transfer A B).PosDef := by
  have hu : IsUnit (CFC.sqrt A) := (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  have hp := hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)
  rwa [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq] at hp

theorem transfer_congr_pow (hA : A.PosDef) (B : Matrix α α ℝ) (r : ℕ) :
    CFC.sqrt A * (transfer A B)^r * CFC.sqrt A = (A*B)^r * A := by
  have hs := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  induction r with
  | zero => simp only [pow_zero, mul_one, one_mul, hs]
  | succ r ih =>
    rw [pow_succ', pow_succ', ← Matrix.mul_assoc, transfer,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs]
    simp only [transfer, Matrix.mul_assoc] at ih ⊢
    rw [ih]

end Haldane.Model.Minor
