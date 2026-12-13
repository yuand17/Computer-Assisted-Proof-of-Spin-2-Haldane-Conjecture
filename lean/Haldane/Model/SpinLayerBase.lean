import Haldane.Model.StableLayerIndex
import Haldane.Model.SpinLadder

/-!
# One local commutator in a spatial layer

When multiplying a checkerboard layer by an operator on one of its
pairs, every other pair gives the same scalar factor on the two sides.
Summing over the two changed letters leaves the ordinary two-site
matrix product. The pair order is (j, j − 1), including the wraparound.
-/

noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps Haldane.Stable
open scoped Kronecker

variable {L : ℕ} {b : Bool}

private abbrev PairOp := Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ

private theorem factored_bond (he : Even L) (i : LayerIndex L b) (R : PairOp)
    (x y : Slice L) :
    ∃ d : ℂ, ∀ x' y' : Slice L,
      (∀ l, l ≠ i.val → l ≠ (finRotate L).symm i.val → x' l = x l) →
      (∀ l, l ≠ i.val → l ≠ (finRotate L).symm i.val → y' l = y l) →
      spaceLayer R L b x' y' =
        R (x' i.val, x' ((finRotate L).symm i.val))
          (y' i.val, y' ((finRotate L).symm i.val)) * d := by
  let prev (j : LayerIndex L b) := (finRotate L).symm j.val
  have hp (j : LayerIndex L b) : decide (Odd (prev j).val) = !b :=
    (parity_prev he _).trans (by rw [j.property])
  have other (j k : LayerIndex L b) : j.val ≠ prev k := by
    intro h
    have hb := j.property
    rw [h, hp] at hb
    cases b <;> contradiction
  refine ⟨∏ j ∈ Finset.univ.erase i, R (x j.val, x (prev j)) (y j.val, y (prev j)), ?_⟩
  intro x' y' hx hy
  have hf (j : Fin L) : j ∈ Finset.univ.filter (fun j : Fin L => decide (Odd j.val) = b)
      ↔ decide (Odd j.val) = b := by simp
  simp only [spaceLayer, Matrix.of_apply, Finset.prod_subtype _ hf]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji := (Finset.mem_erase.mp hj).1
  have hji' : j.val ≠ i.val := mt Subtype.ext hji
  have hprev : prev j ≠ prev i := (finRotate L).symm.injective.ne hji'
  change R (x' j.val, x' (prev j)) (y' j.val, y' (prev j)) = _
  rw [hx _ hji' (other j i), hx _ (other i j).symm hprev,
    hy _ hji' (other j i), hy _ (other i j).symm hprev]

theorem commute_bond_spaceLayer (hL : 2 ≤ L) (he : Even L) (i : LayerIndex L b)
    {X R : PairOp} (h : Commute X R) :
    Commute (bondOp i.val ((finRotate L).symm i.val) X) (spaceLayer R L b) := by
  let j := i.val
  let k := (finRotate L).symm i.val
  have hjk : j ≠ k := by
    have h₀ := ne_finRotate hL k
    rw [show finRotate L k = j from (finRotate L).apply_symm_apply _] at h₀
    exact h₀.symm
  show bondOp j k X * spaceLayer R L b = spaceLayer R L b * bondOp j k X
  ext x y : 1
  obtain ⟨d,hd⟩ := factored_bond he i R x y
  have hl : (bondOp j k X * spaceLayer R L b) x y =
      (X * R) (x j, x k) (y j, y k) * d := by
    simp only [Matrix.mul_apply, bondOp, of_apply, ite_mul, zero_mul]
    rw [sum_ite_agree_off hjk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hd _ y (fun l hl hl' => update_update_of_ne x p hl hl') (fun _ _ _ => rfl)]
    change X _ ((Function.update (Function.update x j p.1) k p.2) j,
      (Function.update (Function.update x j p.1) k p.2) k) *
      (R ((Function.update (Function.update x j p.1) k p.2) j,
        (Function.update (Function.update x j p.1) k p.2) k) (y j, y k) * d) = _
    rw [Function.update_of_ne hjk, Function.update_self, Function.update_self, mul_assoc]
  have hr : (spaceLayer R L b * bondOp j k X) x y =
      (R * X) (x j, x k) (y j, y k) * d := by
    have eq (z : Slice L) :
        (∀ l, l ≠ j → l ≠ k → z l = y l) ↔ (∀ l, l ≠ j → l ≠ k → y l = z l) :=
      ⟨fun f l hl hk => (f l hl hk).symm, fun f l hl hk => (f l hl hk).symm⟩
    simp only [Matrix.mul_apply, bondOp, of_apply, mul_ite, mul_zero, eq]
    rw [sum_ite_agree_off hjk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hd x _ (fun _ _ _ => rfl) (fun l hl hl' => update_update_of_ne y p hl hl')]
    change (R (x j,x k) ((Function.update (Function.update y j p.1) k p.2) j,
      (Function.update (Function.update y j p.1) k p.2) k) * d) *
      X ((Function.update (Function.update y j p.1) k p.2) j,
        (Function.update (Function.update y j p.1) k p.2) k) (y j, y k) = _
    rw [Function.update_of_ne hjk, Function.update_self, Function.update_self, mul_right_comm]
  rw [hl, hr, h.eq]

end Haldane.Model
