import Haldane.Model.MinorProjector

/-! Spin-half generators acting on individual strands. -/
noncomputable section
namespace Haldane.Model.Minor
open Matrix

variable {ι : Type} [DecidableEq ι]

def bitPlus (p : ι) : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.of fun S T => if p ∈ S ∧ T = S.erase p then 1 else 0

def bitMinus (p : ι) : Matrix (Finset ι) (Finset ι) ℂ := (bitPlus p)ᴴ

def bitZ (p : ι) : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.diagonal fun S => if p ∈ S then 1/2 else -1/2

end Haldane.Model.Minor
