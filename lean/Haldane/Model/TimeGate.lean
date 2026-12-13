import Haldane.Model.SpinZ
import Haldane.Model.Checker

/-! The Marshall-signed two-site propagator in the orthonormal magnetic
basis. The first site in each ordered pair is the left end of its bond.
All entries are unshifted. -/
noncomputable section
namespace Haldane.Model
open Matrix NormedSpace
open scoped Kronecker

def realZ := magneticZ.map Complex.re
def realRaise := raising.map Complex.re

def signedExchange : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ :=
  realZ ⊗ₖ realZ - (1/2 : ℝ) • (realRaise ⊗ₖ realRaiseᵀ + realRaiseᵀ ⊗ₖ realRaise)

def timeGate (τ : ℝ) : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ :=
  exp ((-τ) • signedExchange)

def timeGateC (τ : ℝ) : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ :=
  (timeGate τ).map Complex.ofReal

def timeTrace (n p : ℕ) (t : ℝ) : ℝ :=
  trace ((timeLayer (timeGate (t/p)) n false * timeLayer (timeGate (t/p)) n true)^p)

def timeTraceC (n p : ℕ) (t : ℝ) : ℂ :=
  trace ((timeLayer (timeGateC (t/p)) n false * timeLayer (timeGateC (t/p)) n true)^p)

theorem timeLayer_cast (τ : ℝ) (n : ℕ) (o : Bool) :
    (timeLayer (timeGate τ) n o).map Complex.ofReal = timeLayer (timeGateC τ) n o := by
  ext x y : 1
  simp only [timeLayer, of_apply, map_apply, Complex.ofReal_prod, timeGateC]

theorem timeTrace_cast (n p : ℕ) (t : ℝ) : (timeTrace n p t : ℂ) = timeTraceC n p t := by
  let f := Complex.ofRealHom.mapMatrix (m := Fin n → Fin 5)
  have hcast : ∀ X : Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℝ,
      ((trace X : ℝ) : ℂ) = trace (f X) := fun X => AddMonoidHom.map_trace Complex.ofRealHom X
  have h (o : Bool) : f (timeLayer (timeGate (t/p)) n o) =
      timeLayer (timeGateC (t/p)) n o := timeLayer_cast _ _ _
  rw [timeTrace, hcast, map_pow, map_mul, h, h, timeTraceC]

end Haldane.Model
