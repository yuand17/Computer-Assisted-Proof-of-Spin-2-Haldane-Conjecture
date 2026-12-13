import Haldane.Model.SpinCharge

/-!
# Connectivity by nearest-neighbour magnetic exchanges

A left shift across a non-wrapping bond strictly decreases the sum of
site index times occupation. Every nonempty closed set of configurations
therefore contains a word on which no left shift is possible. Such a word
has a prefix of fours, at most one partial letter and a suffix of zeros,
so its total occupation determines it uniquely.
-/

namespace Haldane.Model
open CertifiedGaps

variable {L : ℕ} {q : Fin (4*L+1)}

/-- Transfer of a single unit of magnetic occupation in either direction. -/
def Adj (σ τ : Sector L q) : Prop :=
  ∃ j k : Fin L, k = finRotate L j ∧ (∀ i, i ≠ j → i ≠ k → σ.val i = τ.val i) ∧
    (((σ.val j).val = (τ.val j).val + 1 ∧ (τ.val k).val = (σ.val k).val + 1) ∨
     ((τ.val j).val = (σ.val j).val + 1 ∧ (σ.val k).val = (τ.val k).val + 1))

theorem Adj.symm {σ τ : Sector L q} (h : Adj σ τ) : Adj τ σ := by
  obtain ⟨j,k,hk,hoff,hstep⟩ := h
  exact ⟨j,k,hk,fun i hj hi => (hoff i hj hi).symm, hstep.symm⟩

private def cost (σ : Sector L q) : ℕ := ∑ i, i.val * (σ.val i).val

private theorem cost_pair (σ : Sector L q) {j k : Fin L} (h : j ≠ k) :
    cost σ = j.val * (σ.val j).val + k.val * (σ.val k).val +
      ∑ i ∈ (Finset.univ.erase j).erase k, i.val * (σ.val i).val := by
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ k⟩
  rw [cost, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ hk, add_assoc]

private theorem lower_cost (σ : Sector L q) {j k : Fin L}
    (hjk : k.val = j.val + 1) (hv : (σ.val j).val < 4) (hp : 0 < (σ.val k).val) :
    ∃ τ, Adj σ τ ∧ cost τ < cost σ := by
  have hne : j ≠ k := by omega
  have hr : k = finRotate L j := by
    apply Fin.ext
    rw [val_finRotate, ite_eq_right (by omega : j.val + 1 ≠ L), hjk]
  let a : Fin 5 := ⟨(σ.val j).val + 1, by omega⟩
  let b : Fin 5 := ⟨(σ.val k).val - 1, by omega⟩
  let t := Function.update (Function.update σ.val j a) k b
  have off : ∀ i, i ≠ j → i ≠ k → σ.val i = t i := by
    intro i hi hk
    simp [t, hi, hk]
  have ha : (t j).val = (σ.val j).val + 1 := by simp [t, hne, a]
  have hb : (σ.val k).val = (t k).val + 1 := by
    simp only [t, Function.update_self, b]
    omega
  have hq : occupation t = q :=
    (occupation_eq_of_pair hne off (by omega)).symm.trans σ.property
  let τ : Sector L q := ⟨t,hq⟩
  refine ⟨τ, ⟨j,k,hr,off,Or.inr ⟨ha,hb⟩⟩, ?_⟩
  have eq : (∑ i ∈ (Finset.univ.erase j).erase k, i.val * (σ.val i).val) =
      ∑ i ∈ (Finset.univ.erase j).erase k, i.val * (τ.val i).val := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hik, hi⟩ := Finset.mem_erase.mp hi
    rw [off i (Finset.mem_erase.mp hi).1 hik]
  rw [cost_pair τ hne, cost_pair σ hne, eq]
  apply Nat.add_lt_add_right
  change j.val * (t j).val + k.val * (t k).val <
    j.val * (σ.val j).val + k.val * (σ.val k).val
  rw [ha, hb, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
  omega

private def Packed (σ : Sector L q) : Prop :=
  ∀ j k : Fin L, j < k → (σ.val j).val < 4 → (σ.val k).val = 0

private theorem packed_of_minimum (σ : Sector L q)
    (h : ∀ τ, Adj σ τ → cost σ ≤ cost τ) : Packed σ := by
  intro j k hjk hv
  have go (n : ℕ) : ∀ i : Fin L, i.val ≤ n → j < i → (σ.val i).val = 0 := by
    induction n with
    | zero => intro i hi hji; omega
    | succ n ih =>
      intro i hi hji
      let r : Fin L := ⟨i.val - 1, by omega⟩
      have hr : i.val = r.val + 1 := by dsimp [r]; omega
      have hr' : (σ.val r).val < 4 := by
        by_cases he : j = r
        · rw [← he]; exact hv
        · rw [ih r (by omega) (by omega)]
          decide
      by_contra! hpos
      obtain ⟨τ,hτ,hlt⟩ := lower_cost σ hr hr' (by omega)
      exact hlt.not_ge (h τ hτ)
  exact go k.val k le_rfl hjk

private theorem packed_le {σ τ : Sector L q} (hs : Packed σ) (ht : Packed τ) (i : Fin L) :
    (τ.val i).val ≤ (σ.val i).val := by
  by_contra! hi
  have le (j : Fin L) : (σ.val j).val ≤ (τ.val j).val := by
    by_contra! hj
    rcases lt_trichotomy i j with h | h | h
    · have := hs i j h (by omega)
      omega
    · subst i; omega
    · have := ht j i h (by omega)
      omega
  have hsum := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => le j)
    ⟨i, Finset.mem_univ i, hi⟩
  change (occupation σ.val).val < (occupation τ.val).val at hsum
  rw [σ.property, τ.property] at hsum
  exact lt_irrefl _ hsum

private theorem packed_unique {σ τ : Sector L q} (hs : Packed σ) (ht : Packed τ) :
    σ = τ := by
  apply Subtype.ext
  funext i
  exact Fin.ext (le_antisymm (packed_le ht hs i) (packed_le hs ht i))

private theorem closed_contains_packed (P : Sector L q → Prop)
    (step : ∀ i j, Adj i j → P i → P j) (base : ∃ i, P i) :
    ∃ σ, P σ ∧ Packed σ := by
  classical
  obtain ⟨x,hx⟩ := base
  have hn : (Finset.univ.filter P).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx⟩⟩
  obtain ⟨σ,hσ,hm⟩ := Finset.exists_min_image _ cost hn
  have hp := (Finset.mem_filter.mp hσ).2
  refine ⟨σ,hp,packed_of_minimum σ ?_⟩
  intro τ hτ
  exact hm τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,step σ τ hτ hp⟩)

/-- Every nonempty set closed under single-unit exchanges is the full sector. -/
theorem sector_connected (_hL : 2 ≤ L) (q : Fin (4*L+1)) (P : Sector L q → Prop)
    (step : ∀ i j, Adj i j → P i → P j) (base : ∃ i, P i) : ∀ i, P i := by
  obtain ⟨σ,hσ,hs⟩ := closed_contains_packed P step base
  intro i
  by_contra hi
  obtain ⟨τ,hτ,ht⟩ := closed_contains_packed (fun x => ¬P x)
    (fun x y h hx hy => hx (step y x h.symm hy)) ⟨i,hi⟩
  exact hτ (packed_unique hs ht ▸ hσ)

end Haldane.Model
