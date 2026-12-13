import Haldane.Model.SpinLadder
import Haldane.Model.MinorTransfer
import Haldane.Model.TimeGate

/-! The real blocks of the spatial transfer at positive time. -/
noncomputable section
namespace Haldane.Model
open Matrix

abbrev RealSliceMat (L : ℕ) := Matrix (Slice L) (Slice L) ℝ

variable {L : ℕ}

abbrev spaceBlock (A : RealSliceMat L) (q : Fin (4*L+1)) : Matrix (Sector L q) (Sector L q) ℝ :=
  A.submatrix (Subtype.val : Sector L q → Slice L) Subtype.val

abbrev spaceSector (A B : RealSliceMat L) (q : Fin (4*L+1)) :=
  Minor.transfer (spaceBlock A q) (spaceBlock B q)

def PreservesCharge (A : RealSliceMat L) : Prop :=
  ∀ i j, occupation i ≠ occupation j → A i j = 0

theorem spaceSector_pos {A B : RealSliceMat L} (hA : A.PosDef) (hB : B.PosDef)
    (q : Fin (4*L+1)) : (spaceSector A B q).PosDef :=
  Minor.transfer_pos (hA.submatrix Subtype.val_injective) (hB.submatrix Subtype.val_injective)

def firstRank (q : Fin (4*L+1)) : Fin (Fintype.card (Sector L q)) :=
  ⟨0, Fintype.card_pos_iff.mpr (sector_nonempty L q)⟩

def spaceTop {A B : RealSliceMat L} (hA : A.PosDef) (hB : B.PosDef)
    (q : Fin (4*L+1)) : ℝ :=
  (spaceSector_pos hA hB q).isHermitian.eigenvalues₀ (firstRank q)

abbrev spatialLayer (L : ℕ) (τ : ℝ) (b : Bool) : RealSliceMat L :=
  spaceLayer (turnGate (timeGate τ)) L b

end Haldane.Model
