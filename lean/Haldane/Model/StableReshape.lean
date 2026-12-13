import Haldane.Model.StableGateForm
import Haldane.Model.StablePair
import Mathlib.Tactic.FinCases

/-!
# Stability under turning a two-site gate

With the input strands complemented in the symbol, the two extra
complements in the spatial reading exactly turn the operation into a
permutation of variables. The two binomial factors of the symmetric
embedding are unchanged as a product.
-/
noncomputable section
namespace Haldane.Stable
open Haldane.Model Haldane.Model.Minor Matrix

private abbrev W := Finset (Strands 2)
private abbrev Pair := ℂ × ℂ

private def row (s t : W) : W :=
  assemble ![siteSet s 0, (siteSet t 0)ᶜ]

private def col (s t : W) : W :=
  assemble ![(siteSet s 1)ᶜ, siteSet t 1]

private theorem turn_invol (p : W × W) :
    (row (row p.1 p.2) (col p.1 p.2), col (row p.1 p.2) (col p.1 p.2)) = p := by
  obtain ⟨s,t⟩ := p
  apply Prod.ext <;> apply (siteSetEquiv 2).injective <;> funext k <;>
    fin_cases k <;> simp [row, col]

private def rotation : W × W ≃ W × W where
  toFun p := (row p.1 p.2, col p.1 p.2)
  invFun p := (row p.1 p.2, col p.1 p.2)
  left_inv := turn_invol
  right_inv := turn_invol

private def rotate (D : Matrix W W ℂ) : Matrix W W ℂ :=
  Matrix.of fun s t => D (row s t) (col s t)

private def half (k : Fin 2) (x y : Strands 2 → Pair) : Strands 2 → Pair :=
  fun i => if i.1 = 0 then x (k,i.2) else y (k,i.2)

private theorem mon_two (x : Strands 2 → Pair) (s : W) :
    mon x s = mon (fun j => x (0,j)) (siteSet s 0) *
      mon (fun j => x (1,j)) (siteSet s 1) := by
  unfold mon
  rw [Fintype.prod_prod_type, Fin.prod_univ_two]
  simp only [mem_siteSet]

private theorem compl_set (s : W) (i : Fin 2) :
    siteSet sᶜ i = (siteSet s i)ᶜ := by ext; simp

private theorem rotate_monomial (x y : Strands 2 → Pair) (s t : W) :
    mon x (row s t) * mon y (col s t)ᶜ = mon (half 0 x y) s * mon (half 1 x y) tᶜ := by
  rw [mon_two x, mon_two y, mon_two (half 0 x y), mon_two (half 1 x y)]
  simp [compl_set, row, col, half]
  ring

private theorem symbol_rotate (D : Matrix W W ℂ) (x y : Strands 2 → Pair) :
    symbol (rotate D) x y = symbol D (half 0 x y) (half 1 x y) := by
  let f := fun p : W × W => D p.1 p.2 * mon (half 0 x y) p.1 * mon (half 1 x y) p.2ᶜ
  calc
    symbol (rotate D) x y = ∑ p : W × W, f (rotation p) := by
      rw [Fintype.sum_prod_type]
      unfold symbol
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      change D (row s t) (col s t) * mon x s * mon y tᶜ =
        D (row s t) (col s t) * mon (half 0 x y) (row s t) * mon (half 1 x y) (col s t)ᶜ
      rw [mul_assoc, mul_assoc, ← rotate_monomial]
      have he := turn_invol (s,t)
      rw [show row (row s t) (col s t) = s from congrArg Prod.fst he,
        show col (row s t) (col s t) = t from congrArg Prod.snd he]
    _ = _ := by rw [rotation.sum_comp, Fintype.sum_prod_type]; rfl

private theorem half_closed {x y : Strands 2 → Pair} (hx : ∀ i, ClosedPair (x i))
    (hy : ∀ i, ClosedPair (y i)) (k : Fin 2) (i : Strands 2) : ClosedPair (half k x y i) := by
  unfold half
  split
  · exact hx _
  · exact hy _

private theorem stable_rotate {D : Matrix W W ℂ} (h : IsStable D) :
    IsStable (rotate D) := by
  have hm : Set.MapsTo rotate {M | Strict M} {M | Strict M} := by
    intro M hM x y hx hy
    rw [symbol_rotate]
    exact (show Strict M from hM) _ _ (half_closed hx hy _) (half_closed hx hy _)
  have hc : Continuous rotate := continuous_matrix fun s t =>
    continuous_id.matrix_elem (row s t) (col s t)
  exact hm.closure hc h

private theorem project_row (s t : W) :
    (project (row s t) 0, project (row s t) 1) =
      (project s 0, (project t 0).rev) := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp [row, project, Fin.val_rev, Finset.card_compl]

private theorem project_col (s t : W) :
    (project (col s t) 0, project (col s t) 1) =
      ((project s 1).rev, project t 1) := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp [col, project, Fin.val_rev, Finset.card_compl]

private theorem normalize_turn (s t : W) :
    Minor.normalize (row s t) * Minor.normalize (col s t) =
      Minor.normalize s * Minor.normalize t := by
  have he (u : Finset (Fin 4)) : Nat.choose 4 uᶜ.card = Nat.choose 4 u.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.choose_symm (by simpa using Finset.card_le_univ u)
  simp only [Minor.normalize, Fin.prod_univ_two, row, col, project, siteSet_assemble,
    Matrix.cons_val_zero, Matrix.cons_val_one, he]
  ring

/-- Diagrammatic turn of the physical gate lifted to the strand matrix. -/
private theorem turn_embedding (G : Gate) :
    V 2 * gateForm (turnGate G) * (V 2)ᴴ = rotate (V 2 * gateForm G * (V 2)ᴴ) := by
  ext s t
  rw [rotate, Matrix.of_apply, V_conjugate, V_conjugate]
  simp only [gateForm, Matrix.of_apply, project_row, project_col, turnGate]
  rw [mul_right_comm, mul_right_comm _ (G _ _) _, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    normalize_turn]

/-- The same four sets occur in the two symbols up to reordering. -/
theorem stable_turn (G : Gate) (h : IsStable (V 2 * gateForm G * (V 2)ᴴ)) :
    IsStable (V 2 * gateForm (turnGate G) * (V 2)ᴴ) := by
  rw [turn_embedding]
  exact stable_rotate h

end Haldane.Stable
