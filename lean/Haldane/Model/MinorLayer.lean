import Haldane.Model.Checker
import Haldane.Model.SpinPath
import Mathlib.Analysis.Matrix.Order

/-!
# Positivity and magnetic connectivity of the spatial checkerboard

Each spatial layer reads all sites exactly once, in pairs (i, i−1).
The sector support follows by adding the occupation equalities of the
pairs. Nearest-neighbour moves have positive weight in one of the layers
and can be accompanied by a diagonal step in the other.
-/

noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps
open scoped Kronecker

private def tensorCopies {d : Type} (G : Matrix d d ℝ) (α : Type) [Fintype α] :
    Matrix (α → d) (α → d) ℝ := Matrix.of fun σ τ => ∏ i, G (σ i) (τ i)

private theorem tensorCopies_posDef {d : Type} [Fintype d] {G : Matrix d d ℝ}
    (hg : G.PosDef) (α : Type) [Fintype α] : (tensorCopies G α).PosDef := by
  classical
  refine Fintype.induction_empty_option (P := fun t => (tensorCopies G t).PosDef)
    ?_ ?_ ?_ α
  · intro α β _ e ih
    let _ := Fintype.ofEquiv β e.symm
    let f : (β → d) → (α → d) := fun x => x ∘ e
    have hf : Function.Injective f := by
      intro x y h
      funext b
      obtain ⟨a,rfl⟩ := e.surjective b
      exact congrFun h a
    have he : tensorCopies G β = (tensorCopies G α).submatrix f f := by
      ext x y
      exact (e.prod_comp (fun i => G (x i) (y i))).symm
    rw [he]
    exact ih.submatrix hf
  ·
    have he : tensorCopies G PEmpty = 1 := by
      ext x y
      simp [tensorCopies, Matrix.one_apply, Subsingleton.elim x y]
    rw [he]
    exact Matrix.PosDef.one
  · intro α _ ih
    let f : (Option α → d) → d × (α → d) := fun x => (x none, x ∘ some)
    have hf : Function.Injective f := by
      intro x y h
      funext a
      cases a with
      | none => exact congrArg Prod.fst h
      | some i => exact congrFun (congrArg Prod.snd h) i
    have he : tensorCopies G (Option α) = (G ⊗ₖ tensorCopies G α).submatrix f f := by
      ext x y
      exact Fintype.prod_option (fun i => G (x i) (y i))
    rw [he]
    exact (hg.kronecker ih).submatrix hf

variable {G : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ} {n : ℕ}

private theorem rotate_parity (hn : Even n) (i : Fin n) :
    decide (Odd (finRotate n i).val) = !decide (Odd i.val) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    Nat.odd_iff, Nat.odd_iff, val_finRotate]
  rw [Nat.even_iff] at hn
  split <;> omega

theorem spaceLayer_posDef (hn : Even n) (hg : G.PosDef) (b : Bool) :
    (spaceLayer G n b).PosDef := by
  let S := {i : Fin n // decide (Odd i.val) = b}
  let f : (Fin n → Fin 5) → S → Fin 5 × Fin 5 :=
    fun x i => (x i.val, x ((finRotate n).symm i.val))
  have hf : Function.Injective f := by
    intro x y h
    funext i
    by_cases hi : decide (Odd i.val) = b
    · exact congrArg Prod.fst (congrFun h ⟨i, hi⟩)
    · have hr : decide (Odd (finRotate n i).val) = b := by
        rw [rotate_parity hn, Bool.not_eq]
        exact hi
      have he := congrArg Prod.snd (congrFun h ⟨finRotate n i, hr⟩)
      simpa only [f, Equiv.symm_apply_apply] using he
  have he : spaceLayer G n b = (tensorCopies G S).submatrix f f := by
    ext x y
    simp only [spaceLayer, Matrix.of_apply]
    exact Finset.prod_subtype _ (p := fun i : Fin n => decide (Odd i.val) = b)
      (by simp) _
  rw [he]
  exact (tensorCopies_posDef hg S).submatrix hf

theorem spaceLayer_nonneg (hg : ∀ x y, 0 ≤ G x y) (b : Bool)
    (σ τ : Fin n → Fin 5) : 0 ≤ spaceLayer G n b σ τ := by
  simp only [spaceLayer, Matrix.of_apply]
  exact Finset.prod_nonneg fun _ _ => hg _ _

private theorem occupation_sum (hn : Even n) (b : Bool) (σ : Fin n → Fin 5) :
    (occupation σ).val =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => decide (Odd i.val) = b),
        ((σ i).val + (σ ((finRotate n).symm i)).val) := by
  rw [Finset.sum_add_distrib]
  let p (i : Fin n) := decide (Odd i.val) = b
  have he : (∑ i ∈ Finset.univ.filter p, (σ ((finRotate n).symm i)).val) =
      ∑ i ∈ Finset.univ.filter (fun i => ¬p i), (σ i).val := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (finRotate n)
      (fun i => if p i then (σ ((finRotate n).symm i)).val else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [p, Equiv.symm_apply_apply, rotate_parity hn i]
    simp only [Bool.not_eq]
  rw [he, Finset.sum_filter_add_sum_filter_not]
  rfl

theorem spaceLayer_off (hn : Even n) (hg : ∀ x y, 0 ≤ G x y)
    (hp : ∀ x y, 0 < G x y ↔ x.1.val + x.2.val = y.1.val + y.2.val)
    (b : Bool) (σ τ : Fin n → Fin 5) (h : occupation σ ≠ occupation τ) :
    spaceLayer G n b σ τ = 0 := by
  by_contra hne
  apply h
  apply Fin.ext
  rw [occupation_sum hn b, occupation_sum hn b]
  refine Finset.sum_congr rfl fun i hi => ?_
  apply (hp (σ i,σ ((finRotate n).symm i)) (τ i,τ ((finRotate n).symm i))).mp
  exact lt_of_le_of_ne (hg _ _) fun hz => hne (Finset.prod_eq_zero hi hz.symm)

theorem spaceLayer_diag
    (hp : ∀ x y, 0 < G x y ↔ x.1.val + x.2.val = y.1.val + y.2.val)
    (b : Bool) (σ : Fin n → Fin 5) : 0 < spaceLayer G n b σ σ := by
  simp only [spaceLayer, Matrix.of_apply]
  exact Finset.prod_pos fun _ _ => (hp _ _).mpr rfl

end Haldane.Model
