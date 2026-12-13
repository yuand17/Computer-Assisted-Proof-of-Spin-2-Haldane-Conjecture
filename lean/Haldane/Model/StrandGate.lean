import Haldane.Model.StableGateSymbols

/-! The signed exchange of two binary strands. -/
noncomputable section
namespace Haldane.Model.Minor
open Haldane.Stable Matrix

def hPair : PairMatrix ℂ :=
  (1/4:ℂ) • (1 : PairMatrix ℂ) - (1/2:ℂ) • (singlet.map Complex.ofRealHom)

end Haldane.Model.Minor
