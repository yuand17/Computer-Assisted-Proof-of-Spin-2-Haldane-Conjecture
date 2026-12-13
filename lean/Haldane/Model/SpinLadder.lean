import Haldane.Model.SpinComparison
import Haldane.Model.SpinMarshall
import Haldane.Bounds.TrialSector

/-! The signed spin algebra on a temporal slice and the largest
eigenvalue of a spatial transfer matrix in a given charge sector. -/
noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps

abbrev Slice (L : ℕ) := Fin L → Fin 5
abbrev SliceMat (L : ℕ) := Matrix (Slice L) (Slice L) ℂ

def signMatrix (L : ℕ) : SliceMat L := diagonal (fun σ => (subSign σ : ℂ))
def axial (L : ℕ) : SliceMat L := diagonal (fun σ => (magnetization σ : ℂ))
def signedPlus (L : ℕ) := signMatrix L * siteSum raising L * signMatrix L

variable {L : ℕ}

abbrev sectorOp (T : SliceMat L) (q : Fin (4*L+1)) : Matrix (Sector L q) (Sector L q) ℂ :=
  T.submatrix (Subtype.val : Sector L q → Slice L) Subtype.val

def sectorMax {T : SliceMat L} (hT : T.IsHermitian) (q : Fin (4*L+1)) : ℝ :=
  (hT.submatrix (Subtype.val : Sector L q → Slice L)).eigenvalues₀
    ⟨0, Fintype.card_pos_iff.mpr (sector_nonempty L q)⟩

theorem sign_sq (L : ℕ) : signMatrix L * signMatrix L = 1 := by
  rw [signMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext σ
  rw [← Complex.ofReal_mul, ← sq, subSign_sq, Complex.ofReal_one]

theorem sign_star (L : ℕ) : (signMatrix L)ᴴ = signMatrix L := by
  ext i j
  by_cases h : i = j <;> simp [signMatrix, h, Ne.symm]

theorem sign_axial (L : ℕ) : signMatrix L * axial L = axial L * signMatrix L := by
  rw [signMatrix, axial, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext σ
  exact mul_comm _ _

def signEquiv (L : ℕ) : SliceMat L ≃⋆ₐ[ℂ] SliceMat L :=
  Unitary.conjStarAlgAut ℂ (SliceMat L)
    ⟨signMatrix L, Matrix.mem_unitaryGroup_iff'.mpr (by
      change (signMatrix L)ᴴ * signMatrix L = 1
      rw [sign_star, sign_sq])⟩

theorem signEquiv_apply (X : SliceMat L) :
    signEquiv L X = signMatrix L * X * signMatrix L := by
  change signMatrix L * X * (signMatrix L)ᴴ = _
  rw [sign_star]

theorem signed_comm (L : ℕ) :
    axial L * signedPlus L - signedPlus L * axial L = signedPlus L ∧
    axial L * (signedPlus L)ᴴ - (signedPlus L)ᴴ * axial L = -(signedPlus L)ᴴ ∧
    signedPlus L * (signedPlus L)ᴴ - (signedPlus L)ᴴ * signedPlus L = (2:ℂ) • axial L := by
  have hz : signEquiv L (siteSum magneticZ L) = axial L := by
    rw [signEquiv_apply, Bounds.total_magnetic_diagonal]
    change signMatrix L * axial L * signMatrix L = _
    rw [sign_axial, Matrix.mul_assoc, sign_sq, Matrix.mul_one]
  have hp : signEquiv L (siteSum raising L) = signedPlus L := signEquiv_apply _
  have hm : signEquiv L (siteSum raising L)ᴴ = (signedPlus L)ᴴ := by
    rw [← hp]
    exact map_star _ _
  obtain ⟨h₁,h₂,h₃⟩ := Bounds.magnetic_ladder_relations L
  exact ⟨by simpa only [map_mul, map_sub, hz, hp] using congrArg (signEquiv L) h₁,
    by simpa only [map_mul, map_sub, map_neg, hz, hm] using congrArg (signEquiv L) h₂,
    by simpa only [map_mul, map_sub, map_smul, hp, hm, hz] using congrArg (signEquiv L) h₃⟩

end Haldane.Model
