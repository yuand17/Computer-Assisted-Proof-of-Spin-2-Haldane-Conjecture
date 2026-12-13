import Haldane.Model.MinorTransfer
import Haldane.Model.MinorSqrt
import Haldane.Model.MinorOrder

/-!
# Eigenvector expansion for the two-layer transfer

The spatial comparison uses the columns of the orthogonal eigenbasis after
multiplication by the positive square root of the first layer. This change
of coordinates preserves independence, and the sandwiched power has the
corresponding Gram expansion.
-/
noncomputable section
namespace Haldane.Model.Minor
open Matrix

variable {α : Type} [Fintype α] [DecidableEq α] {T : Matrix α α ℝ}

theorem ordered_positive (hT : T.PosDef) (i : Fin (Fintype.card α)) :
    0 < hT.isHermitian.eigenvalues₀ i := by
  let e : Fin (Fintype.card α) ≃ α := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he := hT.eigenvalues_pos (e i)
  unfold IsHermitian.eigenvalues at he
  simpa only [e, Equiv.symm_apply_apply] using he

theorem orth_col_ne (hT : T.IsHermitian) (i : Fin (Fintype.card α)) :
    (fun x => orth hT x i) ≠ 0 := by
  intro h
  have hx := congrArg (fun U => U i i) (orth_left hT)
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at hx
  have hh (a : α) : orth hT a i = 0 := congrFun h a
  simp [hh] at hx

theorem orth_col_independent (hT : T.IsHermitian) {C : Matrix α α ℝ} (hC : IsUnit C)
    (i j : Fin (Fintype.card α)) (hij : i ≠ j) :
    ¬ ∃ c : ℝ, ∀ x, (C * orth hT) x j = c * (C * orth hT) x i := by
  rintro ⟨c,hc⟩
  have h : (fun x => orth hT x j) = c • (fun x => orth hT x i) := by
    apply Matrix.mulVec_injective_of_isUnit hC
    rw [Matrix.mulVec_smul]
    exact funext hc
  have ho (x : α) : orth hT x j = c * orth hT x i := congrFun h x
  have hji := congrArg (fun U => U j i) (orth_left hT)
  have hjj := congrArg (fun U => U j j) (orth_left hT)
  simp only [Matrix.mul_apply, transpose_apply, one_apply, hij.symm, ↓reduceIte] at hji hjj
  have hzero : (∑ x, orth hT x j * orth hT x j) = 0 := by
    calc
      _ = c * (∑ x, orth hT x j * orth hT x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ho x]
        ring
      _ = 0 := by rw [hji, mul_zero]
  exact zero_ne_one (hzero.symm.trans hjj)

private theorem orth_power (hT : T.IsHermitian) (r : ℕ) :
    T ^ r * orth hT = orth hT * diagonal (fun i => hT.eigenvalues₀ i ^ r) := by
  have h : T * orth hT = orth hT * diagonal hT.eigenvalues₀ := by
    ext x i
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (orth_eigenvector hT i) x
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      diagonal_mul_diagonal]
    simp only [pow_succ]

theorem sandwich_gram (hT : T.IsHermitian) (C : Matrix α α ℝ) (r : ℕ) (x y : α) :
    (C * T ^ r * Cᵀ) x y = gram hT.eigenvalues₀ ((C * orth hT) x) ((C * orth hT) y) r := by
  let D := diagonal (fun i => hT.eigenvalues₀ i ^ r)
  have he : (C * orth hT) * D * (C * orth hT)ᵀ = C * T ^ r * Cᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc C (orth hT), ← orth_power hT r]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (orth hT) (orth hT)ᵀ,
      orth_right, Matrix.one_mul]
  rw [← he, Matrix.mul_apply, gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply, Matrix.mul_diagonal]
  rw [mul_comm ((C * orth hT) x i)]

end Haldane.Model.Minor
