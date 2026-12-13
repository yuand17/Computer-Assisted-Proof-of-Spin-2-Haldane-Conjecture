import Mathlib.Analysis.Matrix.Order

/-!
# Spectral bounds under a change of sandwich

On a finite real space, an upper bound on the spectrum of √A B √A
transfers to √B A √B, hence to the quadratic inequality B A B ≤ l B.
No commutativity of A and B is needed.
-/
noncomputable section
namespace Haldane.Model.Minor
open Matrix Unitary
open scoped MatrixOrder

variable {α : Type} [Fintype α] [DecidableEq α]

theorem spectral_max_iff {T : Matrix α α ℝ} (hT : T.IsHermitian) {l : ℝ} :
    (l • (1 : Matrix α α ℝ) - T).PosSemidef ↔ ∀ i, hT.eigenvalues i ≤ l := by
  let U : Matrix α α ℝ := hT.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := hT.eigenvectorUnitary.property.2
  have hv : Uᴴ * U = 1 := hT.eigenvectorUnitary.property.1
  have hd : T = U * diagonal hT.eigenvalues * Uᴴ := by
    simpa only [conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] using hT.spectral_theorem
  let D := diagonal (fun i => l - hT.eigenvalues i)
  have hshift : U * D * Uᴴ = l • (1 : Matrix α α ℝ) - T := by
    unfold D
    rw [← diagonal_sub (fun _ => l) hT.eigenvalues, ← smul_one_eq_diagonal,
      Matrix.mul_sub, Matrix.sub_mul, ← hd, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hu]
  have hiff : D.PosSemidef ↔ ∀ i, hT.eigenvalues i ≤ l := by
    simp only [D, posSemidef_diagonal_iff, sub_nonneg]
  rw [← hshift, ← hiff]
  constructor
  · intro h
    have h' := h.conjTranspose_mul_mul_same U
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul,
      Matrix.mul_assoc, hv, Matrix.mul_one] at h'
  · exact fun h => h.mul_mul_conjTranspose_same U

theorem spectral_max {T : Matrix α α ℝ} (hT : T.IsHermitian) {l : ℝ}
    (h : ∀ i, hT.eigenvalues i ≤ l) :
    (l • (1 : Matrix α α ℝ) - T).PosSemidef :=
  (spectral_max_iff hT).mpr h

theorem eig_max {T : Matrix α α ℝ} (hT : T.IsHermitian) {l : ℝ}
    (h : (l • (1 : Matrix α α ℝ) - T).PosSemidef) :
    ∀ i, hT.eigenvalues i ≤ l :=
  (spectral_max_iff hT).mp h

theorem sandwich_max {A B : Matrix α α ℝ} (hA : A.PosDef) (hB : B.PosDef) {l : ℝ}
    (hmax : (l • (1 : Matrix α α ℝ) - CFC.sqrt A * B * CFC.sqrt A).PosSemidef) :
    (l • B - B * A * B).PosSemidef := by
  let X := CFC.sqrt A
  let Y := CFC.sqrt B
  have xx : X * X = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have yy : Y * Y = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hx : Xᴴ = X := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hy : Yᴴ = Y := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have ht : (X * B * X).IsHermitian := by
    simpa only [hx] using isHermitian_conjTranspose_mul_mul X hB.isHermitian
  have hs : (Y * A * Y).IsHermitian := by
    simpa only [hy] using isHermitian_conjTranspose_mul_mul Y hA.isHermitian
  have he : ht.eigenvalues = hs.eigenvalues := by
    apply (ht.eigenvalues_eq_eigenvalues_iff hs).mpr
    calc
      _ = (B * A).charpoly := by
        rw [Matrix.mul_assoc, charpoly_mul_comm X, Matrix.mul_assoc, xx]
      _ = (A * B).charpoly := charpoly_mul_comm _ _
      _ = _ := by
        rw [Matrix.mul_assoc Y, charpoly_mul_comm Y, Matrix.mul_assoc, yy]
  have hl := eig_max ht hmax
  rw [he] at hl
  have h := (spectral_max hs hl).mul_mul_conjTranspose_same Y
  rw [hy, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, yy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, yy,
    Matrix.mul_assoc _ Y Y, yy] at h
  exact h

end Haldane.Model.Minor
