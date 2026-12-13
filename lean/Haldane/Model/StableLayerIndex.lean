import Haldane.Model.Checker
import Mathlib.Tactic.FinCases

/-! An even cycle is a disjoint union of the ordered pairs (i,i-1),
where i has the designated parity. This includes the closing pair. -/
namespace Haldane.Stable
open CertifiedGaps

abbrev LayerIndex (n : ℕ) (b : Bool) := {i : Fin n // decide (Odd i.val) = b}

variable {n : ℕ} {b : Bool}

theorem parity_flip (hn : Even n) (i : Fin n) :
    decide (Odd (finRotate n i).val) = !decide (Odd i.val) := by
  have hnem : Odd (finRotate n i).val ↔ ¬Odd i.val := by
    rw [val_finRotate, Nat.odd_iff, Nat.odd_iff]
    rw [Nat.even_iff] at hn
    split <;> omega
  simp only [hnem, decide_not]

theorem parity_prev (hn : Even n) (i : Fin n) :
    decide (Odd ((finRotate n).symm i).val) = !decide (Odd i.val) := by
  simpa only [Equiv.apply_symm_apply, Bool.not_not] using
    congrArg Bool.not (parity_flip hn ((finRotate n).symm i)).symm

def layerEquiv (hn : Even n) (b : Bool) : (LayerIndex n b × Fin 2) ≃ Fin n where
  toFun p := if p.2 = 0 then p.1.val else (finRotate n).symm p.1.val
  invFun i := if h : decide (Odd i.val) = b then (⟨i,h⟩, 0)
              else (⟨finRotate n i, by rw [parity_flip hn]; exact (Bool.eq_not_iff.mpr (Ne.symm h)).symm⟩, 1)
  left_inv p := by
    obtain ⟨⟨i,hi⟩, j⟩ := p
    fin_cases j
    · simp [hi]
    · have h : ¬decide (Odd ((finRotate n).symm i).val) = b := by
        rw [parity_prev hn, hi]
        simp
      simp [h, -finRotate_apply, -finRotate_symm_apply]
  right_inv i := by
    dsimp only
    split <;> simp [ -finRotate_apply, -finRotate_symm_apply]

theorem layerEquiv_zero (hn : Even n) (i : LayerIndex n b) :
    layerEquiv hn b (i,0) = i.val := rfl

theorem layerEquiv_one (hn : Even n) (i : LayerIndex n b) :
    layerEquiv hn b (i,1) = (finRotate n).symm i.val := rfl

end Haldane.Stable
