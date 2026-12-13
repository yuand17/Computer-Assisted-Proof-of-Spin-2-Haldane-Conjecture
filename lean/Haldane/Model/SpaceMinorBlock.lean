import Haldane.Model.SpaceSetup
import Haldane.Model.MinorSqrt

/-! Occupation blocks of spatial products, powers and square roots. -/
noncomputable section
namespace Haldane.Model
open Matrix
open scoped MatrixOrder

variable {L : ℕ} {A B : RealSliceMat L}

theorem PreservesCharge.mul (ha : PreservesCharge A) (hb : PreservesCharge B) :
    PreservesCharge (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : occupation i = occupation k
  · rw [hb k j (hik ▸ hij), mul_zero]
  · rw [ha i k hik, zero_mul]

theorem PreservesCharge.pow (ha : PreservesCharge A) (r : ℕ) :
    PreservesCharge (A ^ r) := by
  induction r with
  | zero =>
    intro i j hij
    have h : i ≠ j := fun e => hij (congrArg occupation e)
    rw [pow_zero, Matrix.one_apply_ne h]
  | succ r ih =>
    rw [pow_succ]
    exact ih.mul ha

theorem PreservesCharge.sqrt (ha : PreservesCharge A) : PreservesCharge (CFC.sqrt A) :=
  Minor.sqrt_block occupation ha

theorem spaceBlock_mul (ha : PreservesCharge A) (B : RealSliceMat L) (q : Fin (4*L+1)) :
    spaceBlock (A * B) q = spaceBlock A q * spaceBlock B q :=
  Minor.block_submatrix_mul occupation ha q B

theorem spaceBlock_pow (ha : PreservesCharge A) (q : Fin (4*L+1)) (r : ℕ) :
    spaceBlock (A ^ r) q = spaceBlock A q ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, spaceBlock, Matrix.submatrix_one _ Subtype.val_injective]
  | succ r ih =>
    rw [pow_succ', spaceBlock_mul ha, ih, pow_succ']

theorem spaceBlock_sqrt (hA : A.PosDef) (ha : PreservesCharge A) (q : Fin (4*L+1)) :
    spaceBlock (CFC.sqrt A) q = CFC.sqrt (spaceBlock A q) :=
  Minor.sqrt_submatrix occupation hA ha q

theorem spaceSector_eq (hA : A.PosDef) (ha : PreservesCharge A) (hb : PreservesCharge B)
    (q : Fin (4*L+1)) : spaceBlock (Minor.transfer A B) q = spaceSector A B q := by
  rw [Minor.transfer, spaceBlock_mul (ha.sqrt.mul hb), spaceBlock_mul ha.sqrt,
    spaceBlock_sqrt hA ha]
  rfl

end Haldane.Model
