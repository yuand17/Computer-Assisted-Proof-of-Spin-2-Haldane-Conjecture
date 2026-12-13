import Haldane.Model.SpinSymmetry

/-! The completed squares at individual bonds, before minimizing over fields. -/
noncomputable section
namespace Haldane.Model.Field
open Matrix CertifiedGaps

variable {n : ℕ}

def weight (v : (Fin n → Fin 5) → ℂ) : ℝ := (star v ⬝ᵥ v).re

def segment (i j : Fin n) (b : ℝ) (v : (Fin n → Fin 5) → ℂ) : ℝ :=
  ∑ a : Fin 3, weight ((siteOp i (S a) *ᵥ v) + (siteOp j (S a) *ᵥ v) -
    ((if a = 2 then b else 0 : ℝ) : ℂ) • v)

def cost (b : Fin n → ℝ) (v : (Fin n → Fin 5) → ℂ) : ℝ :=
  ∑ i, segment i (finRotate n i) (b i) v

end Haldane.Model.Field
