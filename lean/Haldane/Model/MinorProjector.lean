import Haldane.Model.MinorStrands

/-!
# The symmetric strand projector

Complexifying the real embedding preserves orthogonality. Its range
projection has constant kernel within each fiber of the site counts
and vanishes between distinct fibers.
-/
noncomputable section
namespace Haldane.Model.Minor
open Matrix

variable {L : ℕ}

def V (L : ℕ) : Matrix (Finset (Strands L)) (Fin L → Fin 5) ℂ :=
  (embedding L).map Complex.ofRealHom

theorem V_apply (s : Finset (Strands L)) (σ : Fin L → Fin 5) :
    V L s σ = if project s = σ then (normalize s : ℂ) else 0 := by
  by_cases e : project s = σ <;> simp [V, embedding, e]

theorem V_adj (L : ℕ) :
    (V L)ᴴ = (embedding L)ᵀ.map Complex.ofRealHom := by
  ext σ s
  simp [V]

theorem V_orth (L : ℕ) : (V L)ᴴ * V L = 1 := by
  rw [V_adj, V, ← Matrix.map_mul, embedding_orth]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem V_times (A : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ)
    (s : Finset (Strands L)) (τ : Fin L → Fin 5) :
    (V L * A) s τ = (normalize s : ℂ) * A (project s) τ := by
  simp only [Matrix.mul_apply, V_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]

theorem V_conjugate (A : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ)
    (s t : Finset (Strands L)) :
    (V L * A * (V L)ᴴ) s t =
      (normalize s : ℂ) * A (project s) (project t) * (normalize t : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [V_times, Matrix.conjTranspose_apply, V_apply, apply_ite (star : ℂ → ℂ),
    star_zero, Complex.star_def, Complex.conj_ofReal, mul_ite, mul_zero, Fintype.sum_ite_eq]

def symmProjection (L : ℕ) : Matrix (Finset (Strands L)) (Finset (Strands L)) ℂ :=
  V L * (V L)ᴴ

theorem symmProjection_apply (s t : Finset (Strands L)) :
    symmProjection L s t =
      if project s = project t then (multiplicity (project s) : ℂ)⁻¹ else 0 := by
  have h := V_conjugate (1 : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ) s t
  rw [Matrix.mul_one, Matrix.one_apply] at h
  rw [symmProjection, h]
  split
  · next e =>
    have hn : normalize s = normalize t := by unfold normalize; rw [e]
    rw [mul_one, ← hn, ← Complex.ofReal_mul, ← sq, normalize_sq]
    simp
  · simp

theorem symmProjection_hermitian (L : ℕ) : (symmProjection L).IsHermitian := by
  simp [Matrix.IsHermitian, symmProjection, Matrix.conjTranspose_mul]

theorem symmProjection_sq (L : ℕ) :
    symmProjection L * symmProjection L = symmProjection L := by
  rw [symmProjection, ← Matrix.mul_assoc, Matrix.mul_assoc (V L), V_orth, Matrix.mul_one]

def siteSetEquiv (L : ℕ) : Finset (Strands L) ≃ (Fin L → Finset (Fin 4)) where
  toFun := siteSet
  invFun := assemble
  left_inv := assemble_siteSet
  right_inv v := funext (siteSet_assemble v)

@[simp] theorem siteSetEquiv_apply (s : Finset (Strands L)) (i : Fin L) :
    siteSetEquiv L s i = siteSet s i := rfl

theorem siteSet_mem_iff (s : Finset (Strands L)) (i : Fin L) (j : Fin 4) :
    j ∈ siteSet s i ↔ (i,j) ∈ s := mem_siteSet s i j

theorem symmProjection_prod (s t : Finset (Strands L)) :
    symmProjection L s t = ∏ i, if (siteSet s i).card = (siteSet t i).card
      then (Nat.choose 4 (siteSet s i).card : ℂ)⁻¹ else 0 := by
  have he : (∀ i ∈ Finset.univ, (siteSet s i).card = (siteSet t i).card) ↔
      project s = project t := by
    constructor
    · exact fun h => funext fun i => Fin.ext (h i (Finset.mem_univ _))
    · exact fun h i _ => congrArg Fin.val (congrFun h i)
  rw [symmProjection_apply, Finset.prod_ite_zero, Finset.prod_inv_distrib,
    multiplicity, Nat.cast_prod]
  by_cases h : project s = project t
  · rw [ite_eq_left h, ite_eq_left (he.mpr h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt he.mp h)]

end Haldane.Model.Minor
