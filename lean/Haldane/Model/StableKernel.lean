import Haldane.Model.StableTrotter
import Haldane.Model.StableProjector
import Haldane.Model.StrandExchange

/-!
# Stability of the signed spin-two heat kernel on symmetric strands

Each physical bond gives sixteen strand pairs. The signed Hamiltonian
intertwines their sum with the symmetric embedding. The projected heat
kernel is therefore the strand exponential times the symmetric projector.
-/
noncomputable section
namespace Haldane.Model.Minor
open Haldane.Stable NormedSpace CertifiedGaps Matrix

theorem projected_stable {L : ℕ} {α : Type*} [Fintype α]
    (i j : α → Strands L) (hne : ∀ a, i a ≠ j a)
    (H : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ)
    (h : (∑ a, embedPair (i a) (j a) hPair) * V L = V L * H)
    {t : ℝ} (ht : 0 ≤ t) :
    IsStable (V L * exp ((-(t:ℂ)) • H) * (V L)ᴴ) := by
  have h₀ := stable_trotter (fun a => embedPair (i a) (j a) hPair)
    (fun a _ hu hu' => stable_embedded_euler (hne a) hu hu') ht
  have him := exp_intertwine h (-t)
  rw [Complex.ofReal_neg] at him
  rw [← him, Matrix.mul_assoc]
  exact h₀.mul (stable_projector L)

theorem heat_stable {L : ℕ} (hL : 2 ≤ L) (he : Even L) {t : ℝ} (ht : 0 ≤ t) :
    IsStable (V L * exp ((-(t:ℂ)) • signedHamiltonian L) * (V L)ᴴ) := by
  refine projected_stable (fun z : Fin L × Fin 4 × Fin 4 => (z.1,z.2.1))
    (fun z => (finRotate L z.1,z.2.2)) ?_ _ (signedH_intertwine hL he) ht
  exact fun z e => ne_finRotate hL z.1 (congrArg Prod.fst e)

theorem kernel_stable {L : ℕ} (hL : 2 ≤ L) (he : Even L) (r : ℕ) :
    IsStable (kernel L r subSign) := by
  rw [kernel_signed]
  simpa only [Complex.ofReal_natCast] using
    heat_stable hL he (Nat.cast_nonneg r : 0 ≤ (r : ℝ))

end Haldane.Model.Minor
