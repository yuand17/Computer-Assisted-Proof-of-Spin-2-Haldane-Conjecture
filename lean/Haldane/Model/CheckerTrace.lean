import Haldane.Model.Checker
import Haldane.Model.CheckerIndex

/-!
# Rotation of the checkerboard

Both traces are expanded over the same set of configurations of the
space-time torus. Alternating the complement on one sublattice turns each
physical gate into its spatial reshaping. The argument works at any
positive finite depth and requires no condition on the entries of the gate.
-/
noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps

variable {𝕜 : Type*} [CommSemiring 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem path_forward (M : Bool → Matrix ι ι 𝕜) {q : ℕ} (hq : 0 < q) :
    trace ((M false * M true)^q) =
      ∑ x : Fin (2*q) → ι, ∏ i, M (decide (Odd i.val)) (x i) (x (finRotate (2*q) i)) := by
  let e := ((parityEquiv q).symm.arrowCongr (Equiv.refl ι)).trans
    (Equiv.sumArrowEquivProdArrow (Fin q) (Fin q) ι)
  have he (x : Fin (2*q) → ι) :
      e x = ((fun i => x (parityEquiv q (.inl i))), (fun i => x (parityEquiv q (.inr i)))) :=
    rfl
  let f (z : (Fin q → ι) × (Fin q → ι)) :=
    ∏ i, M false (z.1 i) (z.2 i) * M true (z.2 i) (z.1 (finRotate q i))
  calc
    _ = ∑ z, f z := by
      rw [trace_pow_eq_sum_closedPath _ hq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.mul_apply, Fintype.prod_sum, f]
    _ = _ := by
      symm
      refine Fintype.sum_equiv e _ _ fun x => ?_
      rw [← (parityEquiv q).prod_comp, Fintype.prod_sum_type, he]
      unfold f
      rw [Finset.prod_mul_distrib]
      have h0 (i : Fin q) : decide (Odd (parityEquiv q (.inl i)).val) = false := by
        simp only [parity_even, decide_eq_false_iff_not, Nat.odd_iff]
        omega
      have h1 (i : Fin q) : decide (Odd (parityEquiv q (.inr i)).val) = true := by
        simp only [parity_odd, decide_eq_true_eq, Nat.odd_iff]
        omega
      simp only [h0, h1, parity_next_even, parity_next_odd]

private theorem path_backward (M : Bool → Matrix ι ι 𝕜) {q : ℕ} (hq : 0 < q) :
    trace ((M false * M true)^q) =
      ∑ x : Fin (2*q) → ι, ∏ i, M (decide (Odd i.val)) (x i) (x ((finRotate (2*q)).symm i)) := by
  let N (b : Bool) := (M (!b))ᵀ
  have he : (M false * M true)ᵀ = N false * N true := transpose_mul _ _
  rw [← trace_transpose, transpose_pow, he, path_forward _ hq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.prod_comp (finRotate (2*q)) (fun i =>
    M (decide (Odd i.val)) (x i) (x ((finRotate (2*q)).symm i)))]
  simp only [N, transpose_apply, odd_finRotate_iff (even_two_mul q),
    Equiv.symm_apply_apply, decide_not]

private def checkerFlip {n t : ℕ} (i : Fin n) (j : Fin t) (a : Fin 5) : Fin 5 :=
  if decide (Odd i.val) = decide (Odd j.val) then a else a.rev

private def turnPath (n t : ℕ) :
    (Fin t → Fin n → Fin 5) ≃ (Fin n → Fin t → Fin 5) where
  toFun a i j := checkerFlip i j (a j i)
  invFun x j i := checkerFlip i j (x i j)
  left_inv a := by
    funext j i
    simp only [checkerFlip]
    split <;> simp
  right_inv x := by
    funext i j
    simp only [checkerFlip]
    split <;> simp

omit [CommSemiring 𝕜] in
private theorem turn_entry (G : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) 𝕜)
    {n t : ℕ} (hn : Even n) (ht : Even t) (a : Fin t → Fin n → Fin 5)
    (i : Fin n) (j : Fin t)
    (h : decide (Odd i.val) = decide (Odd j.val)) :
    let x := turnPath n t a
    turnGate G (x i j, x i ((finRotate t).symm j))
      (x (finRotate n i) j, x (finRotate n i) ((finRotate t).symm j)) =
    G (a j i, a j (finRotate n i)) (a ((finRotate t).symm j) i,
      a ((finRotate t).symm j) (finRotate n i)) := by
  have hprev : Odd ((finRotate t).symm j).val ↔ ¬Odd j.val := by
    have he := odd_finRotate_iff ht ((finRotate t).symm j)
    rw [Equiv.apply_symm_apply] at he
    rw [he, not_not]
  simp only [turnPath, Equiv.coe_fn_mk, checkerFlip, hprev, odd_finRotate_iff hn, decide_not, h,
    turnGate, Matrix.of_apply]
  cases decide (Odd j.val) <;> simp

/-- Equation spchecker at zero twist and before the scalar energy shift.
The alternating factors use the actual temporal and spatial orderings,
including the two gates crossing the boundaries of the torus. -/
theorem checkerboard_trace (G : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) 𝕜)
    {m p : ℕ} (hm : 0 < m) (hp : 0 < p) :
    trace ((timeLayer G (2*m) false * timeLayer G (2*m) true)^p) =
    trace ((spaceLayer (turnGate G) (2*p) false * spaceLayer (turnGate G) (2*p) true)^m) := by
  rw [path_backward (timeLayer G (2*m)) hp, path_forward (spaceLayer (turnGate G) (2*p)) hm]
  refine Fintype.sum_equiv (turnPath (2*m) (2*p)) _ _ fun a => ?_
  simp only [timeLayer, spaceLayer, Matrix.of_apply, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : decide (Odd i.val) = decide (Odd j.val)
  · rw [ite_eq_left h, ite_eq_left h.symm]
    exact (turn_entry G (even_two_mul m) (even_two_mul p) a i j h).symm
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

end Haldane.Model
