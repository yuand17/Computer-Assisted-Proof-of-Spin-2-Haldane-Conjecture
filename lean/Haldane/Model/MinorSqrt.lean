import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The positive square root in a charge decomposition

The columns of a square root stay in their charge sectors because all
diagonal sector projections commute with the original matrix. Restriction
then preserves the square, and positivity fixes the branch uniquely.
-/

namespace Haldane.Model.Minor
open Matrix
open scoped MatrixOrder ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α] {A B : Matrix α α ℝ}

theorem sqrt_isUnit (h : A.PosDef) : IsUnit (CFC.sqrt A) :=
  (CFC.isUnit_sqrt_iff A h.posSemidef.nonneg).mpr h.isUnit

theorem sqrt_posDef (h : A.PosDef) : (CFC.sqrt A).PosDef :=
  (CFC.sqrt_nonneg A).posSemidef.posDef_iff_isUnit.mpr (sqrt_isUnit h)

theorem sqrt_transpose (A : Matrix α α ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq

theorem sqrt_mul_self (h : A.PosDef) : CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg

/-- No symmetry or positivity is required of the commuting matrix. -/
theorem sqrt_commute (h : Commute A B) : Commute (CFC.sqrt A) B := by
  rw [CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

private theorem complex_nonneg (h : 0 ≤ A) : 0 ≤ A.map Complex.ofReal := by
  obtain ⟨M, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  change 0 ≤ (Mᴴ * M).map Complex.ofRealHom
  rw [Matrix.map_mul, conjTranspose_map _ (by intro x; simp)]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

theorem sqrt_complex_of_nonneg (h : A.PosSemidef) :
    (CFC.sqrt A).map Complex.ofReal = CFC.sqrt (A.map Complex.ofReal) := by
  symm
  refine CFC.sqrt_unique ?_ (complex_nonneg (CFC.sqrt_nonneg A))
  change (CFC.sqrt A).map Complex.ofRealHom * (CFC.sqrt A).map Complex.ofRealHom =
    A.map Complex.ofRealHom
  rw [← Matrix.map_mul, CFC.sqrt_mul_sqrt_self A h.nonneg]

theorem sqrt_complex (h : A.PosDef) :
    (CFC.sqrt A).map Complex.ofReal = CFC.sqrt (A.map Complex.ofReal) :=
  sqrt_complex_of_nonneg h.posSemidef

variable {β : Type} [DecidableEq β] (q : α → β)

/-- Fix a sector and commute its diagonal indicator through the square root. -/
theorem sqrt_block (hblock : ∀ i j, q i ≠ q j → A i j = 0)
    (i j : α) (hne : q i ≠ q j) : CFC.sqrt A i j = 0 := by
  let d (r : α) : ℝ := if q r = q i then 1 else 0
  have hc : Commute A (diagonal d) := by
    change A * diagonal d = diagonal d * A
    ext u v
    rw [mul_diagonal, diagonal_mul]
    by_cases huv : q u = q v
    · simp [d, huv, mul_comm]
    · simp [hblock u v huv]
  have h := congrArg (fun M : Matrix α α ℝ ↦ M i j) (sqrt_commute hc).eq
  simpa [mul_diagonal, diagonal_mul, d, Ne.symm hne] using h.symm

omit [DecidableEq α] in
/-- Restriction to a charge sector is multiplicative for a left factor
preserving charges. This applies equally to blocks of dimension zero. -/
theorem block_submatrix_mul (hblock : ∀ i j, q i ≠ q j → A i j = 0) (k : β)
    (B : Matrix α α ℝ) :
    (A * B).submatrix (Subtype.val : {i // q i = k} → α)
        (Subtype.val : {i // q i = k} → α) =
      A.submatrix (Subtype.val : {i // q i = k} → α)
        (Subtype.val : {i // q i = k} → α) *
      B.submatrix (Subtype.val : {i // q i = k} → α)
        (Subtype.val : {i // q i = k} → α) := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t => q t = k) (fun t => A i t * B t j)]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun t _ ↦ ?_)
  rw [hblock i t (fun e => t.property (e.symm.trans i.property)), zero_mul]

theorem sqrt_submatrix_of_nonneg (h : A.PosSemidef)
    (hblock : ∀ i j, q i ≠ q j → A i j = 0) (k : β) :
    (CFC.sqrt A).submatrix (Subtype.val : {i // q i = k} → α)
        (Subtype.val : {i // q i = k} → α) =
      CFC.sqrt (A.submatrix (Subtype.val : {i // q i = k} → α)
        (Subtype.val : {i // q i = k} → α)) := by
  symm
  refine CFC.sqrt_unique ?_ ((CFC.sqrt_nonneg A).posSemidef.submatrix _).nonneg
  rw [← block_submatrix_mul q (sqrt_block q hblock) k, CFC.sqrt_mul_sqrt_self A h.nonneg]

theorem sqrt_submatrix (h : A.PosDef)
    (hblock : ∀ i j, q i ≠ q j → A i j = 0) (k : β) :
    (CFC.sqrt A).submatrix (Subtype.val : {i // q i = k} → α)
        (Subtype.val : {i // q i = k} → α) =
      CFC.sqrt (A.submatrix (Subtype.val : {i // q i = k} → α)
        (Subtype.val : {i // q i = k} → α)) :=
  sqrt_submatrix_of_nonneg q h.posSemidef hblock k

end Haldane.Model.Minor
