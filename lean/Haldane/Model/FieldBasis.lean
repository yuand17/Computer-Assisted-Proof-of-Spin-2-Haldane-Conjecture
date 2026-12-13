import Haldane.Model.FieldTerms
import Haldane.Model.FieldCut

/-!
# A reflected product basis

In the Cartesian spin-two basis complex conjugation is already spin time
reversal. Reflecting the order of the sites on the right then turns its
action into minus right multiplication on the coefficient matrix.
-/
noncomputable section
namespace Haldane.Model.Field
open Matrix CertifiedGaps

abbrev Config (n : ℕ) := Fin n → Fin 5
abbrev State (n : ℕ) := Config n → ℂ
abbrev Mat (k : ℕ) := Matrix (Config k) (Config k) ℂ

variable {n k : ℕ} (σ : Fin k ⊕ Fin k ≃ Fin n)

def glue : Config k × Config k ≃ Config n :=
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (Fin 5)).symm.trans
    (σ.arrowCongr (Equiv.refl _))

theorem glue_l (x y : Config k) (i : Fin k) : glue σ (x,y) (σ (.inl i)) = x i := by
  change Sum.elim x y (σ.symm (σ (.inl i))) = x i
  rw [Equiv.symm_apply_apply]
  rfl

theorem glue_r (x y : Config k) (i : Fin k) : glue σ (x,y) (σ (.inr i)) = y i := by
  change Sum.elim x y (σ.symm (σ (.inr i))) = y i
  rw [Equiv.symm_apply_apply]
  rfl

theorem glue_update_l (x y : Config k) (i : Fin k) (a : Fin 5) :
    Function.update (glue σ (x,y)) (σ (.inl i)) a =
    glue σ (Function.update x i a, y) := by
  funext z
  obtain ⟨j, rfl⟩ := σ.surjective z
  cases j with
  | inl j =>
    by_cases h : j = i
    · subst j; rw [glue_l, Function.update_self, Function.update_self]
    · have h' : σ (.inl j) ≠ σ (.inl i) := by simpa using h
      rw [Function.update_of_ne h',glue_l,glue_l,Function.update_of_ne h]
  | inr j =>
    have h' : σ (.inr j) ≠ σ (.inl i) := by simp
    rw [Function.update_of_ne h',glue_r,glue_r]

theorem glue_update_r (x y : Config k) (i : Fin k) (a : Fin 5) :
    Function.update (glue σ (x,y)) (σ (.inr i)) a =
    glue σ (x, Function.update y i a) := by
  funext z
  obtain ⟨j, rfl⟩ := σ.surjective z
  cases j with
  | inl j =>
    have h' : σ (.inl j) ≠ σ (.inr i) := by simp
    rw [Function.update_of_ne h',glue_l,glue_l]
  | inr j =>
    by_cases h : j = i
    · subst j; rw [glue_r, Function.update_self, Function.update_self]
    · have h' : σ (.inr j) ≠ σ (.inr i) := by simpa using h
      rw [Function.update_of_ne h',glue_r,glue_r,Function.update_of_ne h]

def coeff (v : State n) : Mat k := Matrix.of fun i j => v (glue σ (i,j))
def vector (C : Mat k) : State n :=
  fun z => C ((glue σ).symm z).1 ((glue σ).symm z).2

theorem coeff_vector (C : Mat k) : coeff σ (vector σ C) = C := by
  ext i j
  simp only [coeff, of_apply, vector, Equiv.symm_apply_apply]

theorem weight_sum (v : State n) : weight v = ∑ i, Complex.normSq (v i) := by
  simp only [weight, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem coeff_weight (v : State n) : weight v = hs2 (coeff σ v) := by
  rw [weight_sum, ← Equiv.sum_comp (glue σ) _, Fintype.sum_prod_type, hs2_sum]
  rfl

theorem vector_weight (C : Mat k) : weight (vector σ C) = hs2 C := by
  rw [coeff_weight σ, coeff_vector]

theorem spin_skew (a : Fin 3) (i : Fin k) :
    (siteOp i (S a))ᵀ = -siteOp i (S a) := by
  ext x y
  simp only [transpose_apply, Matrix.neg_apply, siteOp_apply]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [ite_eq_left (fun j hj => (h j hj).symm), ite_eq_left h]
    have hG : G a (y i) (x i) = -G a (x i) (y i) :=
      congrArg (fun M => M (x i) (y i)) (G_transpose a)
    simp [S,hG]
  · rw [ite_eq_right (fun e => h fun j hj => (e j hj).symm), ite_eq_right h, neg_zero]

theorem coeff_l (v : State n) (a : Fin 3) (i : Fin k) :
    coeff σ (siteOp (σ (.inl i)) (S a) *ᵥ v) = siteOp i (S a) * coeff σ v := by
  ext x y
  change (siteOp (σ (.inl i)) (S a) *ᵥ v) (glue σ (x,y)) =
    (siteOp i (S a) *ᵥ (fun t => v (glue σ (t,y)))) x
  simp only [siteOp_mulVec_apply, glue_l, glue_update_l]

theorem coeff_r (v : State n) (a : Fin 3) (i : Fin k) :
    coeff σ (siteOp (σ (.inr i)) (S a) *ᵥ v) = -(coeff σ v * siteOp i (S a)) := by
  rw [← Matrix.mul_neg, ← spin_skew]
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, mul_comm (coeff σ v x _)]
  change (siteOp (σ (.inr i)) (S a) *ᵥ v) (glue σ (x,y)) =
    (siteOp i (S a) *ᵥ (fun t => v (glue σ (x,t)))) y
  simp only [siteOp_mulVec_apply, glue_r, glue_update_r]

theorem coeff_step (v w y : State n) (z : ℂ) :
    coeff σ (v + w - z • y) = coeff σ v + coeff σ w - z • coeff σ y := by
  ext x y
  rfl

theorem segment_swap (i j : Fin n) (b : ℝ) (v : State n) :
    segment i j b v = segment j i b v := by
  unfold segment
  exact Finset.sum_congr rfl fun a _ =>
    congrArg weight (congrArg (fun x => x - (((if a = 2 then b else 0 : ℝ) : ℂ) • v))
      (add_comm _ _))

theorem segment_cross (i : Fin k) (b : ℝ) (v : State n) :
    segment (σ (.inl i)) (σ (.inr i)) b v =
    ∑ a : Fin 3, hs2 (siteOp i (S a) * coeff σ v - coeff σ v * siteOp i (S a) -
      ((if a = 2 then b else 0 : ℝ) : ℂ) • coeff σ v) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_weight σ, coeff_step, coeff_l, coeff_r, ← sub_eq_add_neg]

end Haldane.Model.Field
