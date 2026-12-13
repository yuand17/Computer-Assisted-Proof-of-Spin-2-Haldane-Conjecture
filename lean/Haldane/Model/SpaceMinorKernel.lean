import Haldane.Model.SpaceMinorBlock
import Haldane.Model.SpaceMinorGram
import Haldane.Model.MinorProjector

/-!
# Spatial transfer in strand coordinates

Each power of the transfer `√A B √A` has a stable representative built from
`(A B)^r A`. Its restriction to each occupation sector is the Gram matrix
of the transformed eigenvectors with their corresponding eigenvalue powers.
-/
noncomputable section
namespace Haldane.Model.Minor
open Matrix
open scoped MatrixOrder

variable {L : ℕ} {A B : RealSliceMat L}

def spaceKernel (A B : RealSliceMat L) (r : ℕ) :
    Matrix (Finset (Strands L)) (Finset (Strands L)) ℂ :=
  V L * (((A*B)^r * A).map Complex.ofReal) * (V L)ᴴ

theorem spaceKernel_off (ha : PreservesCharge A) (hb : PreservesCharge B)
    (r : ℕ) (s t : Finset (Strands L)) (hne : s.card ≠ t.card) :
    spaceKernel A B r s t = 0 := by
  have h : occupation (project s) ≠ occupation (project t) := by
    intro he
    exact hne (by simpa only [occupation_project] using congrArg Fin.val he)
  rw [spaceKernel, V_conjugate, Matrix.map_apply,
    (((ha.mul hb).pow r).mul ha) _ _ h, Complex.ofReal_zero, mul_zero, zero_mul]

theorem spaceKernel_real (A B : RealSliceMat L) (r : ℕ) (s t : Finset (Strands L)) :
    (spaceKernel A B r s t).im = 0 := by
  rw [spaceKernel, V_conjugate, Matrix.map_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_im]

theorem spaceKernel_symm (hA : A.PosDef) (hB : B.PosDef) (r : ℕ) (s t : Finset (Strands L)) :
    spaceKernel A B r s t = spaceKernel A B r t s := by
  have hh : ((A*B)^r * A)ᵀ = (A*B)^r * A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← transfer_congr_pow hA B,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (sqrt_posDef hA).isHermitian.eq, ((transfer_pos hA hB).isHermitian.pow r).eq,
      Matrix.mul_assoc]
  have ht := congrArg (fun M => M (project s) (project t)) hh
  simp only [transpose_apply] at ht
  rw [spaceKernel, V_conjugate, V_conjugate, Matrix.map_apply, Matrix.map_apply, ht]
  ring

/-- The value of the transformed eigenvector on a strand fibre. -/
def spaceRow (hA : A.PosDef) (hB : B.PosDef) (q : Fin (4*L+1)) (s : Finset (Strands L))
    (i : Fin (Fintype.card (Sector L q))) : ℝ :=
  if h : occupation (project s) = q then
    normalize s * (CFC.sqrt (spaceBlock A q) * orth (spaceSector_pos hA hB q).isHermitian)
      ⟨project s,h⟩ i
  else 0

private theorem spaceBlock_gram (hA : A.PosDef) (hB : B.PosDef)
    (ha : PreservesCharge A) (hb : PreservesCharge B)
    (r : ℕ) (q : Fin (4*L+1)) (x y : Sector L q) :
    ((A*B)^r * A) x.val y.val =
      gram (spaceSector_pos hA hB q).isHermitian.eigenvalues₀
        ((CFC.sqrt (spaceBlock A q) * orth (spaceSector_pos hA hB q).isHermitian) x)
        ((CFC.sqrt (spaceBlock A q) * orth (spaceSector_pos hA hB q).isHermitian) y) r := by
  change spaceBlock ((A*B)^r * A) q x y = _
  rw [spaceBlock_mul ((ha.mul hb).pow r), spaceBlock_pow (ha.mul hb),
    spaceBlock_mul ha, ← sandwich_gram, sqrt_transpose, spaceSector,
    transfer_congr_pow (hA.submatrix Subtype.val_injective)]

theorem spaceKernel_gram (hA : A.PosDef) (hB : B.PosDef)
    (ha : PreservesCharge A) (hb : PreservesCharge B)
    (r : ℕ) (q : Fin (4*L+1)) (s t : Finset (Strands L))
    (hs : s.card = q.val) (ht : t.card = q.val) :
    spaceKernel A B r s t =
      (gram (spaceSector_pos hA hB q).isHermitian.eigenvalues₀
        (spaceRow hA hB q s) (spaceRow hA hB q t) r : ℂ) := by
  have h₁ : occupation (project s) = q := Fin.ext ((occupation_project s).trans hs)
  have h₂ : occupation (project t) = q := Fin.ext ((occupation_project t).trans ht)
  let x : Sector L q := ⟨project s,h₁⟩
  let y : Sector L q := ⟨project t,h₂⟩
  rw [spaceKernel, V_conjugate, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [spaceBlock_gram hA hB ha hb r q x y, gram, Finset.mul_sum, Finset.sum_mul, gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [spaceRow, h₁, h₂, dite_true, x, y]
  ring

end Haldane.Model.Minor
