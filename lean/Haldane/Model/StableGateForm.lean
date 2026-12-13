import Haldane.Model.Checker
import Haldane.Model.MinorProjector

/-! Express a two-site gate in the physical convention used by the
strand embedding. The order is site zero followed by site one. -/
namespace Haldane.Stable

abbrev Gate := Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ

def gateForm (G : Gate) : Matrix (Fin 2 → Fin 5) (Fin 2 → Fin 5) ℂ :=
  Matrix.of fun s t => G (s 0, s 1) (t 0, t 1)

end Haldane.Stable
