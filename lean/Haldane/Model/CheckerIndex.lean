import CertifiedGaps.Ring.Hamiltonian

/-! Checkerboard indexing of an even cycle, including the closing bond. -/

namespace Haldane.Model
open CertifiedGaps

/-- Interleave the two sublattices. The inverse reads the low bit and
divides the old coordinate by two. -/
def parityEquiv (p : ℕ) : Fin p ⊕ Fin p ≃ Fin (2*p) where
  toFun := Sum.elim (fun i => ⟨2*i.val, by omega⟩) (fun i => ⟨2*i.val+1, by omega⟩)
  invFun := fun j => if j.val % 2 = 0 then .inl ⟨j.val/2, by omega⟩
                     else .inr ⟨j.val/2, by omega⟩
  left_inv := by
    intro i
    cases i <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split
    · rw [Sum.inl.injEq, Fin.ext_iff]; dsimp only; omega
    · omega
    · omega
    · rw [Sum.inr.injEq, Fin.ext_iff]; dsimp only; omega
  right_inv := by
    intro j
    apply Fin.ext
    dsimp only
    split <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> omega

theorem parity_even {p : ℕ} (i : Fin p) :
    (parityEquiv p (.inl i)).val = 2*i.val := rfl

theorem parity_odd {p : ℕ} (i : Fin p) :
    (parityEquiv p (.inr i)).val = 2*i.val+1 := rfl

theorem parity_next_even {p : ℕ} (i : Fin p) :
    finRotate (2*p) (parityEquiv p (.inl i)) = parityEquiv p (.inr i) := by
  apply Fin.ext
  rw [val_finRotate, parity_even, parity_odd]
  split <;> omega

theorem parity_next_odd {p : ℕ} (i : Fin p) :
    finRotate (2*p) (parityEquiv p (.inr i)) = parityEquiv p (.inl (finRotate p i)) := by
  apply Fin.ext
  rw [val_finRotate, parity_odd, parity_even, val_finRotate]
  split_ifs <;> omega

end Haldane.Model
