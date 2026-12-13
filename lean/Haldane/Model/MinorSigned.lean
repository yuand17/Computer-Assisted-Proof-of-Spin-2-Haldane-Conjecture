import Haldane.Model.MinorKernel
import Haldane.Model.MinorProjector
import Haldane.Model.SpinMarshall

/-! The Marshall transformation is an involution. It transports the
Hamiltonian and every heat kernel in the same magnetic product basis. -/
noncomputable section
namespace Haldane.Model.Minor
open Matrix NormedSpace

def signedHamiltonian (L : ℕ) :=
  diagonal (fun σ : Fin L → Fin 5 => (subSign σ : ℂ)) * magneticHamiltonian L *
    diagonal (fun σ : Fin L → Fin 5 => (subSign σ : ℂ))

theorem sign_involution (L : ℕ) :
    diagonal (fun σ : Fin L → Fin 5 => (subSign σ : ℂ)) *
      diagonal (fun σ => (subSign σ : ℂ)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext σ
  rw [← Complex.ofReal_mul, ← sq, subSign_sq, Complex.ofReal_one]

theorem signed_heat (L : ℕ) (t : ℂ) :
    exp (t • signedHamiltonian L) =
      diagonal (fun σ => (subSign σ : ℂ)) * exp (t • magneticHamiltonian L) *
        diagonal (fun σ => (subSign σ : ℂ)) := by
  let U : (Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ)ˣ :=
    ⟨_, _, sign_involution L, sign_involution L⟩
  rw [signedHamiltonian, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact Matrix.exp_units_conj U _

theorem kernel_signed (L r : ℕ) :
    kernel L r subSign = V L * exp ((-(r:ℂ)) • signedHamiltonian L) * (V L)ᴴ := by
  rw [kernel_eq, signed_heat, V_adj]
  rfl

end Haldane.Model.Minor
