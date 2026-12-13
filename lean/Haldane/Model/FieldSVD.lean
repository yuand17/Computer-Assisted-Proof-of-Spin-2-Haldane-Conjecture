import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# A singular value decomposition for the reflecting cut

The coefficient matrix of a state need not have full rank. We diagonalize its
Gram matrix and extend the isometry between the ranges of the two factors.
This avoids inverting any zero singular value.
-/
namespace Haldane.Model.Field

open Matrix
open scoped ComplexOrder

private theorem extend_range {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B : E →ₗ[ℂ] E)
    (h : ∀ x y, inner ℂ (A x) (A y) = inner ℂ (B x) (B y)) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ x, U (A x) = B x := by
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hr (x : LinearMap.range A) : A (g x) = x := by
    exact congrArg Subtype.val (DFunLike.congr_fun hg x)
  have hIso : ∀ x y : LinearMap.range A,
      inner ℂ ((B.comp g) x) ((B.comp g) y) = inner ℂ x y := by
    intro x y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h, hr, hr]
    rfl
  let L := (B.comp g).isometryOfInner hIso
  refine ⟨L.extend, fun x => ?_⟩
  change L.extend (A.rangeRestrict x) = B x
  rw [LinearIsometry.extend_apply]
  change B (g (A.rangeRestrict x)) = B x
  rw [← sub_eq_zero, ← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), ← h, map_sub, hr]
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem toLin_mul (A B : Matrix ι ι ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin :=
  Matrix.toLpLin_mul 2 2 2 A B

/-- Two square factors of the same Gram matrix are related by a left unitary. -/
theorem left_unitary_of_gram (A B : Matrix ι ι ℂ) (h : Aᴴ * A = Bᴴ * B) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * A = B := by
  have h' := congrArg Matrix.toEuclideanLin h
  rw [toLin_mul, toLin_mul, toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin_conjTranspose_eq_adjoint] at h'
  obtain ⟨u, hu⟩ := extend_range A.toEuclideanLin B.toEuclideanLin (by
    intro x y
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right B.toEuclideanLin]
    exact congrArg (inner ℂ x) (DFunLike.congr_fun h' y))
  let U : Matrix ι ι ℂ := Matrix.toEuclideanLin.symm u.toLinearMap
  have he : U.toEuclideanLin = u.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨U, Matrix.toEuclideanLin.injective ?_, Matrix.toEuclideanLin.injective ?_⟩
  · rw [toLin_mul, toEuclideanLin_conjTranspose_eq_adjoint, he]
    rw [show Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) = LinearMap.id from
      Matrix.toLpLin_one 2]
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact u.inner_map_map y x
  · rw [toLin_mul, he]
    exact LinearMap.ext hu

/-- Full square SVD, including matrices with a nontrivial kernel. -/
theorem exists_svd (C : Matrix ι ι ℂ) :
    ∃ (U V : Matrix ι ι ℂ) (s : ι → ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 ≤ s i) ∧
      C = U * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ := by
  let h := Matrix.posSemidef_conjTranspose_mul_self C
  let V : Matrix ι ι ℂ := h.isHermitian.eigenvectorUnitary
  let s (i : ι) : ℝ := Real.sqrt (h.isHermitian.eigenvalues i)
  let D := Matrix.diagonal (fun i => (s i : ℂ))
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hg : Dᴴ * D = (C * V)ᴴ * (C * V) := by
    have hd := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    change Vᴴ * (Cᴴ * C) * V = _ at hd
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ Cᴴ C, hd]
    unfold D
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    change star (s i : ℂ) * (s i : ℂ) = (h.isHermitian.eigenvalues i : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
    exact congrArg Complex.ofReal (Real.sq_sqrt (h.eigenvalues_nonneg i))
  obtain ⟨U, hU, he⟩ := left_unitary_of_gram D (C * V) hg
  refine ⟨U, V, s, hU, hV, fun _ => Real.sqrt_nonneg _, ?_⟩
  change C = U * D * Vᴴ
  rw [he, Matrix.mul_assoc, hV', Matrix.mul_one]

end Haldane.Model.Field
