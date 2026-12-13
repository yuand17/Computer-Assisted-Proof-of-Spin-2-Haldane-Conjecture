import Haldane.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Composing strand symbols

Each label has two homogeneous coordinates. The second is used at each
occupied output strand and at each vacant input strand. With this convention
the anti-diagonal contraction on a shared pair of coordinates implements
ordinary matrix multiplication.
-/

noncomputable section
namespace Haldane.Stable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mon (x : ι → ℂ × ℂ) (S : Finset ι) : ℂ :=
  ∏ i, if i ∈ S then (x i).2 else (x i).1

def symbol (D : Matrix (Finset ι) (Finset ι) ℂ) (x y : ι → ℂ × ℂ) : ℂ :=
  ∑ S, ∑ T, D S T * mon x S * mon y Tᶜ

private def fiber (T U A : Finset ι) (z w : ι → ℂ × ℂ) : ℂ :=
  if T ∩ A = U ∩ A then
    ∏ i ∈ Aᶜ, (if i ∈ T then (z i).1 else (z i).2) *
      (if i ∈ U then (w i).2 else (w i).1)
  else 0

/-- The middle indices agree on the already contracted set `A`. The remaining
coordinates `z` and `w` are independent variables. -/
def partialSymbol (D E : Matrix (Finset ι) (Finset ι) ℂ) (A : Finset ι)
    (x y z w : ι → ℂ × ℂ) : ℂ :=
  ∑ S, ∑ T, ∑ U, ∑ V,
    D S T * mon x S * (E U V * mon y Vᶜ) * fiber T U A z w

variable (D E : Matrix (Finset ι) (Finset ι) ℂ)

theorem partial_empty (x y z w : ι → ℂ × ℂ) :
    partialSymbol D E ∅ x y z w = symbol D x z * symbol E w y := by
  simp only [partialSymbol, symbol, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ =>
    Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
  simp only [fiber, Finset.inter_empty, ↓reduceIte, Finset.compl_empty, Finset.prod_mul_distrib,
    mon, Finset.mem_compl, ite_not]
  ring

theorem partial_univ (x y z w : ι → ℂ × ℂ) :
    partialSymbol D E Finset.univ x y z w = symbol (D * E) x y := by
  have f (T U : Finset ι) :
      fiber T U Finset.univ z w = if U = T then 1 else 0 := by
    simp [fiber, eq_comm]
  simp only [partialSymbol, symbol, f, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm (f := fun V T => D S T * E T V * mon x S * mon y Vᶜ)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [Finset.sum_eq_single T]
  · simp
    ring
  · intro U _ h
    simp [h]
  · simp

private theorem fiber_update (T U : Finset ι) {A : Finset ι} {i : ι} (hi : i ∉ A)
    (z w : ι → ℂ × ℂ) (u v : ℂ × ℂ) :
    fiber T U A (Function.update z i u) (Function.update w i v) =
      (if i ∈ T then u.1 else u.2) * (if i ∈ U then v.2 else v.1) *
      (if T ∩ A = U ∩ A then
        ∏ k ∈ (insert i A)ᶜ, (if k ∈ T then (z k).1 else (z k).2) *
          (if k ∈ U then (w k).2 else (w k).1)
      else 0) := by
  unfold fiber
  split
  · rw [← Finset.mul_prod_erase _ _ (show i ∈ Aᶜ by simpa),
      Function.update_self, Function.update_self]
    have h : (Aᶜ).erase i = (insert i A)ᶜ := by
      ext k
      simp
    rw [h]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := fun he => by subst k; simp at hk
    simp [Function.update_of_ne hki]
  · simp

omit [Fintype ι] in
private theorem inter_insert_eq (T U : Finset ι) {A : Finset ι} {i : ι} (hi : i ∉ A) :
    T ∩ insert i A = U ∩ insert i A ↔ (i ∈ T ↔ i ∈ U) ∧ T ∩ A = U ∩ A := by
  constructor
  · intro h
    constructor
    · simpa using (Finset.ext_iff.mp h i)
    · ext k
      by_cases hki : k = i
      · subst k; simp [hi]
      · simpa [hki] using Finset.ext_iff.mp h k
  · rintro ⟨he, h⟩
    ext k
    by_cases hki : k = i
    · subst k; simpa using he
    · simpa [hki] using Finset.ext_iff.mp h k

private theorem fiber_insert (T U : Finset ι) {A : Finset ι} {i : ι} (hi : i ∉ A)
    (z w : ι → ℂ × ℂ) :
    fiber T U (insert i A) z w =
      fiber T U A (Function.update z i (1, 0)) (Function.update w i (0, 1)) +
      fiber T U A (Function.update z i (0, 1)) (Function.update w i (1, 0)) := by
  rw [fiber_update T U hi, fiber_update T U hi]
  unfold fiber
  simp only [inter_insert_eq T U hi]
  by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;> simp [hT, hU]

theorem partial_insert {A : Finset ι} {i : ι} (hi : i ∉ A)
    (x y z w : ι → ℂ × ℂ) :
    partialSymbol D E (insert i A) x y z w =
      partialSymbol D E A x y (Function.update z i (1, 0)) (Function.update w i (0, 1)) +
      partialSymbol D E A x y (Function.update z i (0, 1)) (Function.update w i (1, 0)) := by
  simp only [partialSymbol, fiber_insert _ _ hi, mul_add, Finset.sum_add_distrib]

theorem partial_quadratic {A : Finset ι} {i : ι} (hi : i ∉ A)
    (x y z w : ι → ℂ × ℂ) (t : ℂ) :
    partialSymbol D E A x y (Function.update z i (1, t)) (Function.update w i (1, t)) =
      partialSymbol D E A x y (Function.update z i (1, 0)) (Function.update w i (1, 0)) +
      (partialSymbol D E A x y (Function.update z i (1, 0)) (Function.update w i (0, 1)) +
        partialSymbol D E A x y (Function.update z i (0, 1)) (Function.update w i (1, 0))) * t +
      partialSymbol D E A x y (Function.update z i (0, 1)) (Function.update w i (0, 1)) * t^2 := by
  simp only [partialSymbol, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ =>
    Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
  simp only [fiber_update _ _ hi]
  by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;> simp [hT, hU] <;> ring_nf

end Haldane.Stable
