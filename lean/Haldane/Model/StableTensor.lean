import Haldane.Model.StablePair
import Haldane.Model.MinorProjector

/-!
# Tensoring a stable four-strand operation over the chain

Regroup the output and input words by their site restrictions. The
complement of an input restricts to the complement at each individual
site. Hence the full symbol is the product of the local symbols. The
tensor-power map is continuous, so the closed stability class is preserved.
-/
noncomputable section
namespace Haldane.Stable
open Haldane.Model.Minor

def siteTensor (L : ℕ) (D : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ) :
    Matrix (Finset (Strands L)) (Finset (Strands L)) ℂ :=
  Matrix.of fun s t => ∏ i, D (siteSet s i) (siteSet t i)

variable {L : ℕ}

private theorem siteSum (f : Fin L → Finset (Fin 4) → ℂ) :
    (∑ s : Finset (Strands L), ∏ i, f i (siteSet s i)) = ∏ i, ∑ a, f i a := by
  rw [Fintype.prod_sum]
  exact (siteSetEquiv L).sum_comp (fun s => ∏ i, f i (s i))

private theorem siteMon (x : Strands L → ℂ × ℂ) (s : Finset (Strands L)) :
    mon x s = ∏ i, mon (fun j => x (i,j)) (siteSet s i) := by
  unfold mon
  rw [Fintype.prod_prod_type]
  simp only [mem_siteSet]

private theorem siteCompl (s : Finset (Strands L)) (i : Fin L) :
    siteSet sᶜ i = (siteSet s i)ᶜ := by
  ext a
  simp

theorem symbol_siteTensor (D : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ)
    (x y : Strands L → ℂ × ℂ) :
    symbol (siteTensor L D) x y =
      ∏ i, symbol D (fun j => x (i,j)) (fun j => y (i,j)) := by
  let p (i : Fin L) (s t : Finset (Fin 4)) :=
    D s t * mon (fun j => x (i,j)) s * mon (fun j => y (i,j)) tᶜ
  calc
    symbol (siteTensor L D) x y =
        ∑ s : Finset (Strands L), ∑ t : Finset (Strands L),
          ∏ i, p i (siteSet s i) (siteSet t i) := by
      unfold symbol
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [siteMon x, siteMon y]
      simp only [siteTensor, Matrix.of_apply, siteCompl, p, Finset.prod_mul_distrib]
    _ = ∑ s : Finset (Strands L), ∏ i, ∑ t, p i (siteSet s i) t :=
      Finset.sum_congr rfl fun s _ => siteSum (fun i t => p i (siteSet s i) t)
    _ = _ := siteSum (fun i s => ∑ t, p i s t)

theorem strict_siteTensor (L : ℕ) {D : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ}
    (hd : Strict D) : Strict (siteTensor L D) := by
  intro x y hx hy
  rw [symbol_siteTensor]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    hd _ _ (fun j => hx (i,j)) (fun j => hy (i,j))

theorem continuous_siteTensor (L : ℕ) : Continuous (siteTensor L) := by
  apply continuous_matrix
  intro s t
  simp only [siteTensor, Matrix.of_apply]
  fun_prop

theorem stable_siteTensor (L : ℕ) {D : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ}
    (hd : IsStable D) : IsStable (siteTensor L D) := by
  have h : Set.MapsTo (siteTensor L) {M | Strict M} {M | Strict M} :=
    fun _ hm => strict_siteTensor L hm
  exact h.closure (continuous_siteTensor L) hd

end Haldane.Stable
