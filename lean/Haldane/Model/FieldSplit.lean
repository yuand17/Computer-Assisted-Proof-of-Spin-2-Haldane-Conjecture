import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Haldane.Model.FieldMin

/-!
# Cutting an even ring across two opposite bonds

On the left the sites increase in cyclic order, on the right they decrease.
The labels on the two sides start together at the chosen cut. Only the
internal bonds of the two sides have indices in `Fin k`.
-/

namespace Haldane.Model.Field

/-- A two-sided numbering for a prescribed bond starting at `i`. -/
theorem split_sites (n k : ℕ) (hn : n = 2*(k+1)) (i : Fin n) :
    ∃ σ : Fin (k+1) ⊕ Fin (k+1) ≃ Fin n,
      σ (.inr 0) = i ∧
      finRotate n (σ (.inr 0)) = σ (.inl 0) ∧
      finRotate n (σ (.inl (Fin.last k))) = σ (.inr (Fin.last k)) ∧
      (∀ j : Fin k, finRotate n (σ (.inl j.castSucc)) = σ (.inl j.succ)) ∧
      (∀ j : Fin k, finRotate n (σ (.inr j.succ)) = σ (.inr j.castSucc)) := by
  cases n with
  | zero => omega
  | succ m =>
    let f : Fin (k+1) ⊕ Fin (k+1) → Fin (m+1) :=
      Sum.elim (fun j => ⟨j.val, by omega⟩) (fun j => ⟨m-j.val, by omega⟩)
    have hbij : Function.Bijective f := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · rintro (a|a) (b|b) h <;> simp [f, Fin.ext_iff] at h ⊢ <;> omega
      · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        omega
    let e := Equiv.ofBijective f hbij
    let perm := (finRotate (m+1)).trans (finCycle i)
    have commute (j : Fin (m+1)) :
        finRotate (m+1) (perm j) = perm (finRotate (m+1) j) := by
      simp only [perm, Equiv.trans_apply, finCycle_apply, finRotate_apply]
      abel
    have hend : e (.inr 0) = Fin.last m := by
      change f (.inr 0) = _
      ext
      simp [f]
    refine ⟨e.trans perm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Equiv.trans_apply, hend]
      simp only [perm, Equiv.trans_apply, finRotate_last, finCycle_apply, zero_add]
    · rw [Equiv.trans_apply e perm, Equiv.trans_apply e perm, commute, hend, finRotate_last]
      rfl
    · rw [Equiv.trans_apply e perm, Equiv.trans_apply e perm, commute]
      apply congrArg perm
      simp only [e, Equiv.ofBijective_apply]
      ext
      rw [coe_finRotate]
      simp [f, Fin.ext_iff]
      split_ifs <;> omega
    · intro j
      rw [Equiv.trans_apply e perm, Equiv.trans_apply e perm, commute]
      apply congrArg perm
      simp only [e, Equiv.ofBijective_apply]
      ext
      rw [coe_finRotate]
      simp [f, Fin.ext_iff]
      omega
    · intro j
      rw [Equiv.trans_apply e perm, Equiv.trans_apply e perm, commute]
      apply congrArg perm
      simp only [e, Equiv.ofBijective_apply]
      ext
      rw [coe_finRotate]
      simp [f, Fin.ext_iff]
      split_ifs <;> omega

/-- The two cut bonds and the internal bonds exhaust the ring. -/
theorem sum_sides {n k : ℕ} {A : Type*} [AddCommMonoid A]
    (σ : Fin (k+1) ⊕ Fin (k+1) ≃ Fin n) (f : Fin n → A) :
    ∑ j, f j = f (σ (.inr 0)) + f (σ (.inl (Fin.last k))) +
      (∑ j : Fin k, f (σ (.inl j.castSucc))) + ∑ j : Fin k, f (σ (.inr j.succ)) := by
  rw [← Equiv.sum_comp σ f, Fintype.sum_sum_type,
    Fin.sum_univ_castSucc (fun j => f (σ (.inl j))),
    Fin.sum_univ_succ (fun j => f (σ (.inr j)))]
  abel

/-- Copy the internal fields of either half with reversed sign on the
opposite half. Both cuts receive zero. The sum of the two support counts
falls by at least two whenever the designated cut carries a nonzero field. -/
theorem copy_fields {n k : ℕ} (σ : Fin (k+1) ⊕ Fin (k+1) ≃ Fin n)
    (b : Fin n → ℝ) (hi : b (σ (.inr 0)) ≠ 0) :
    ∃ f g : Fin n → ℝ, charge f + charge g ≤ 2 * (charge b - 1) ∧
      f (σ (.inr 0)) = 0 ∧ g (σ (.inr 0)) = 0 ∧
      f (σ (.inl (Fin.last k))) = 0 ∧ g (σ (.inl (Fin.last k))) = 0 ∧
      (∀ j : Fin k, f (σ (.inl j.castSucc)) = b (σ (.inl j.castSucc))) ∧
      (∀ j : Fin k, f (σ (.inr j.succ)) = -b (σ (.inl j.castSucc))) ∧
      (∀ j : Fin k, g (σ (.inl j.castSucc)) = -b (σ (.inr j.succ))) ∧
      (∀ j : Fin k, g (σ (.inr j.succ)) = b (σ (.inr j.succ))) := by
  let copy (u : Fin k → ℝ) : Fin n → ℝ := fun i =>
    Sum.elim (Fin.snoc u (0 : ℝ)) (Fin.cons (0 : ℝ) (fun j => -u j)) (σ.symm i)
  have hcharge (u : Fin k → ℝ) :
      charge (copy u) = 2 * ∑ j, nz (u j) := by
    rw [charge, sum_sides σ]
    have h0 : nz 0 = 0 := by simp [nz]
    simp [copy, h0, nz_neg, two_mul]
  let u := fun j : Fin k => b (σ (.inl j.castSucc))
  let v := fun j : Fin k => -b (σ (.inr j.succ))
  refine ⟨copy u, copy v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcharge, hcharge, charge, sum_sides σ]
    have h1 : nz (b (σ (.inr 0))) = 1 := by simp [nz, hi]
    have h2 : 0 ≤ nz (b (σ (.inl (Fin.last k)))) := by
      unfold nz
      split <;> norm_num
    simp only [u, v, nz_neg]
    linarith
  all_goals simp [copy, u, v]

end Haldane.Model.Field
