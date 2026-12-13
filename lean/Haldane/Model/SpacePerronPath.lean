import Haldane.Model.MinorLayer
import Haldane.Model.TurnedPath
import Haldane.Model.StableLayerIndex
import Haldane.Model.SpaceSetup

/-! Any adjacent exchange of the temporal digits can be made in one of
the two spatial layers, with a diagonal step in the other. The resulting
two-layer product is connected on each occupation sector. -/

noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps Haldane.Stable

variable {τ : ℝ} {L : ℕ} {q : Fin (4*L+1)}

theorem turnGate_nonneg (hτ : 0 < τ) (x y : Fin 5 × Fin 5) :
    0 ≤ turnGate (timeGate τ) x y :=
  timeGate_nonneg hτ _ _

theorem turnGate_pos_iff (hτ : 0 < τ) (x y : Fin 5 × Fin 5) :
    0 < turnGate (timeGate τ) x y ↔ x.1.val + x.2.val = y.1.val + y.2.val := by
  simp only [turnGate, of_apply, timeGate_pos_iff hτ]
  have := Fin.rev_add_cast x.2
  have := Fin.rev_add_cast y.1
  omega

variable {G : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ}

private theorem spaceLayer_step (he : Even L)
    (hp : ∀ x y, 0 < G x y ↔ x.1.val + x.2.val = y.1.val + y.2.val)
    {σ ν : Sector L q} (h : Adj σ ν) :
    ∃ b, 0 < spaceLayer G L b σ.val ν.val := by
  obtain ⟨j,k,hk,hoff,hstep⟩ := h
  have hprev : (finRotate L).symm k = j := by rw [hk, Equiv.symm_apply_apply]
  refine ⟨decide (Odd k.val), ?_⟩
  simp only [spaceLayer, of_apply]
  refine Finset.prod_pos fun i hi => (hp _ _).mpr ?_
  dsimp only
  by_cases hik : i = k
  · rw [hik, hprev]
    omega
  have hpar := (Finset.mem_filter.mp hi).2
  have hij : i ≠ j := by
    intro e
    rw [e, hk, parity_flip he] at hpar
    simp at hpar
  have hpk : (finRotate L).symm i ≠ k := by
    intro e
    have hodd := parity_prev he i
    rw [e, hpar] at hodd
    simp at hodd
  have hpj : (finRotate L).symm i ≠ j :=
    hprev ▸ (finRotate L).symm.injective.ne hik
  rw [hoff _ hij hik, hoff _ hpj hpk]

theorem spaceLayer_connected (hL : 2 ≤ L) (he : Even L)
    (hg : ∀ x y, 0 ≤ G x y)
    (hp : ∀ x y, 0 < G x y ↔ x.1.val + x.2.val = y.1.val + y.2.val)
    (q : Fin (4*L+1)) (P : Sector L q → Prop)
    (h : ∀ i j, (spaceBlock (spaceLayer G L false) q *
        spaceBlock (spaceLayer G L true) q) i j ≠ 0 → P j → P i)
    (base : ∃ i, P i) : ∀ i, P i := by
  apply sector_connected hL q P _ base
  intro i j hij
  apply h j i
  apply ne_of_gt
  rw [Matrix.mul_apply]
  refine Finset.sum_pos' (fun k _ => mul_nonneg
    (spaceLayer_nonneg hg _ _ _) (spaceLayer_nonneg hg _ _ _)) ?_
  obtain ⟨b,hb⟩ := spaceLayer_step he hp hij.symm
  cases b with
  | false => exact ⟨i, Finset.mem_univ _, mul_pos hb (spaceLayer_diag hp _ _)⟩
  | true => exact ⟨j, Finset.mem_univ _, mul_pos (spaceLayer_diag hp _ _) hb⟩

end Haldane.Model
