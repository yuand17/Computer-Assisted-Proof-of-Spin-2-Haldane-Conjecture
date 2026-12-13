import Haldane.Model.TurnedFlip
import Haldane.Model.TurnedSum
import Haldane.Model.TurnedWords
import Haldane.Model.TimeLocal
import Haldane.Model.StableKernel
import Haldane.Model.StableReshape
import Mathlib.Analysis.Matrix.Order

/-!
# The turned two-site gate

After the spin flip, each term in the heat expansion contributes a positive
multiple of an outer product of a magnetic word with itself. These words
span the matrix units. The stability proof uses the same signed bond on
the two symmetric strand spaces.
-/
noncomputable section
namespace Haldane.Model
open Matrix NormedSpace CertifiedGaps
open Haldane.Stable Haldane.Model.Minor Haldane.Model.Turned

namespace Turned

private theorem closure_word {A : Matrix (Fin 5) (Fin 5) ℝ}
    (h : A ∈ Submonoid.closure (Set.range letter)) :
    ∃ w : List (Fin 3), (w.map letter).prod = A := by
  induction h using Submonoid.closure_induction with
  | mem A h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨[i], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x ++ y, by rw [List.map_append, List.prod_append]⟩

/-- A nonzero vector cannot be orthogonal to all the generating words.
The letters generate every matrix unit, and the unit at (i,j) tests x(i,j). -/
private theorem word_detects {x : Fin 5 × Fin 5 → ℝ} (hx : x ≠ 0) :
    ∃ k : ℕ, ∃ f : Fin k → Fin 3,
      x ⬝ᵥ (fun p => (List.ofFn fun i => letter (f i)).prod p.1 p.2) ≠ 0 := by
  by_contra! h
  apply hx
  funext ⟨i,j⟩
  have hspan : Matrix.single i j (1 : ℝ) ∈
      (Algebra.adjoin ℝ (Set.range letter)).toSubmodule := letters_generate i j
  rw [Algebra.adjoin_eq_span] at hspan
  have he : x ⬝ᵥ (fun p => Matrix.single i j (1 : ℝ) p.1 p.2) = 0 := by
    refine Submodule.span_induction
      (p := fun A _ => x ⬝ᵥ (fun p => A p.1 p.2) = 0) ?_ ?_ ?_ ?_ hspan
    · intro A hA
      obtain ⟨w, rfl⟩ := closure_word hA
      have hw := h w.length w.get
      change x ⬝ᵥ (fun p => (List.ofFn (letter ∘ w.get)).prod p.1 p.2) = 0 at hw
      rw [← List.map_ofFn, List.ofFn_get] at hw
      exact hw
    · exact dotProduct_zero _
    · intro A B _ _ hA hB
      change x ⬝ᵥ ((fun p => A p.1 p.2) + (fun p => B p.1 p.2)) = 0
      rw [dotProduct_add, hA, hB, zero_add]
    · intro a A _ hA
      change x ⬝ᵥ (a • (fun p => A p.1 p.2)) = 0
      rw [dotProduct_smul, hA, smul_zero]
  have hunit : (fun p : Fin 5 × Fin 5 => Matrix.single i j (1 : ℝ) p.1 p.2) =
      Pi.single (i,j) 1 := by
    funext ⟨a,b⟩
    simp [Matrix.single_apply, Pi.single_apply, eq_comm]
  rw [hunit, dotProduct_single, mul_one] at he
  exact he

/-- Every coefficient of the quadratic form in the exponential series is
nonnegative. A detecting word makes one coefficient strictly positive. -/
private theorem gram_posDef {τ : ℝ} (hτ : 0 < τ) :
    (turn (exp (τ • gramGen))).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨turn_exp_hermitian letter weight τ, ?_⟩
  intro x hx
  rw [star_trivial]
  obtain ⟨k, f, hf⟩ := word_detects hx
  refine lt_of_lt_of_le ?_ (le_hasSum (turn_hasSum letter weight τ x) k ?_)
  · apply mul_pos (by positivity)
    rw [turn_quadratic]
    exact Finset.sum_pos'
      (fun g _ => mul_nonneg (Finset.prod_nonneg fun i _ => (weight_pos (g i)).le) (sq_nonneg _))
      ⟨f, Finset.mem_univ _, mul_pos (Finset.prod_pos fun i _ => weight_pos (f i))
        (sq_pos_of_ne_zero hf)⟩
  · intro j _
    apply mul_nonneg (by positivity)
    rw [turn_quadratic]
    exact Finset.sum_nonneg fun g _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => (weight_pos (g i)).le) (sq_nonneg _)

end Turned

/-- The extra complement on the second index conjugates the Gram matrix by a permutation. -/
theorem turnGate_posDef {τ : ℝ} (hτ : 0 < τ) : (turnGate (timeGate τ)).PosDef := by
  let f := Equiv.prodCongr (Equiv.refl (Fin 5)) (Fin.revPerm (n := 5))
  have he : turnGate (timeGate τ) =
      (turn (exp (τ • gramGen))).submatrix f f := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change timeGate τ (a,c.rev) (b.rev,d) = exp (τ • gramGen) (a,c) (b.rev,d.rev)
    rw [flipped, Fin.rev_rev]
  rw [he]
  exact (gram_posDef hτ).submatrix f.injective

open scoped Matrix.Norms.Operator in
private theorem gateForm_exp (τ : ℝ) (G : Gate) :
    gateForm (exp ((-(τ : ℂ)) • G)) =
      exp ((-(τ : ℂ)) • bondOp (0 : Fin 2) 1 G) := by
  let F := reindexAlgEquiv ℂ ℂ (finTwoArrowEquiv (Fin 5)).symm
  have hc : Continuous F := F.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have he : F G = bondOp 0 1 G := by
    ext x y : 1
    have h : ∀ i : Fin 2, i ≠ 0 → i ≠ 1 → x i = y i := by
      intro i hi hi'
      fin_cases i <;> contradiction
    rw [bondOp, Matrix.of_apply, ite_eq_left h]
    rfl
  change F (exp ((-(τ : ℂ)) • G)) = _
  refine (NormedSpace.map_exp F hc ((-(τ : ℂ)) • G)).trans ?_
  rw [map_smul, he]
  rfl

/-- The strand embedding of one signed gate has a stable symbol.
Turning the gate permutes the variables of that symbol. -/
theorem turnGate_stable {τ : ℝ} (hτ : 0 < τ) :
    IsStable (V 2 * gateForm ((turnGate (timeGate τ)).map Complex.ofReal) * (V 2)ᴴ) := by
  apply stable_turn (timeGateC τ)
  rw [timeGateC_eq_exp, gateForm_exp]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact projected_stable (fun z : Fin 4 × Fin 4 => ((0 : Fin 2),z.1))
    (fun z => ((1 : Fin 2),z.2)) (fun _ h => h01 (congrArg Prod.fst h))
    _ (strand_bond_intertwine h01) hτ.le

end Haldane.Model
