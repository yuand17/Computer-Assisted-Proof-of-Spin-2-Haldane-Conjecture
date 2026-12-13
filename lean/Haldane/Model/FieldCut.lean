import CertifiedGaps.Ring.Gap
import Haldane.Model.FieldSVD

/-! The reflection inequality at a cut. Both reflected states depend only on
the original coefficient matrix, so the same pair may be used simultaneously
for both cuts, for all spin components, and for arbitrary real bond fields. -/
noncomputable section
namespace Haldane.Model.Field
open Matrix
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

/-- Squared Hilbert–Schmidt norm of a state written as a coefficient matrix. -/
def hs2 (C : Matrix ι ι ℂ) : ℝ := (Matrix.trace (Cᴴ * C)).re

theorem hs2_sum (C : Matrix ι ι ℂ) :
    hs2 C = ∑ i, ∑ j, Complex.normSq (C i j) := by
  unfold hs2 Matrix.trace
  rw [Finset.sum_comm (f := fun i j => Complex.normSq (C i j))]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.normSq_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]

theorem hs2_eq_of_square {C P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hp : P * P = C * Cᴴ) : hs2 P = hs2 C := by
  rw [hs2, hP.eq, hp, trace_mul_comm, hs2]

theorem hs2_eq_of_square' {C Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian)
    (hq : Q * Q = Cᴴ * C) : hs2 Q = hs2 C := by
  rw [hs2, hQ.eq, hq, hs2]

variable [DecidableEq ι]

private theorem hs2_unitaries {U V : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (X : Matrix ι ι ℂ) :
    hs2 (U * X * Vᴴ) = hs2 X := by
  rw [hs2, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V,
    Matrix.mul_assoc Xᴴ, hU, Matrix.mul_one, trace_mul_cycle, ← Matrix.mul_assoc,
    hV, Matrix.one_mul, hs2]

/-- The off-diagonal difference, summed over both orders of an index pair.
It is a positive multiple of the squared distance of the two entries. -/
private theorem pair (a b : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (Complex.normSq (a * s - r * a) + Complex.normSq (b * s - r * b)) +
      (Complex.normSq (conj a * r - s * conj a) +
        Complex.normSq (conj b * r - s * conj b)) ≤
    2 * Complex.normSq (a * s - r * b) +
      2 * Complex.normSq (conj a * r - s * conj b) := by
  have hp := mul_nonneg (mul_nonneg hr hs) (Complex.normSq_nonneg (a-b))
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, zero_add, add_zero, sub_zero] at hp ⊢
  linarith only [hp]

omit [DecidableEq ι] in
private theorem sum_pair {f g : ι → ι → ℝ}
    (h : ∀ i j, f i j + f j i ≤ g i j + g j i) :
    ∑ i, ∑ j, f i j ≤ ∑ i, ∑ j, g i j := by
  have hl : ∑ i, ∑ j, (f i j + f j i) ≤ ∑ i, ∑ j, (g i j + g j i) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => h i j)
  simp only [Finset.sum_add_distrib] at hl
  rw [← Finset.sum_comm (f := f), ← Finset.sum_comm (f := g)] at hl
  linarith only [hl]

private theorem diagonal_cut {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (s : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (b : ℝ) :
    let D := Matrix.diagonal (fun i => (s i : ℂ))
    hs2 (A * D - D * A) + hs2 (B * D - D * B) ≤
      2 * hs2 (A * D - D * B - (b : ℂ) • D) := by
  dsimp only
  rw [hs2_sum, hs2_sum, hs2_sum]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply sum_pair
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rcases eq_or_ne i j with rfl | h
  · simp only [mul_comm (A i i), mul_comm (B i i), sub_self, map_zero,
      zero_add]
    exact add_nonneg (mul_nonneg zero_le_two (Complex.normSq_nonneg _))
      (mul_nonneg zero_le_two (Complex.normSq_nonneg _))
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h.symm,
      mul_zero, sub_zero, sub_zero, ← hA.apply j i, ← hB.apply j i]
    exact pair (A i j) (B i j) (hs i) (hs j)

omit [DecidableEq ι] in
private theorem sandwich_hermitian {L : Matrix ι ι ℂ} (h : L.IsHermitian)
    (U : Matrix ι ι ℂ) : (U * L * Uᴴ).IsHermitian := by
  simp only [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
    h.eq, Matrix.mul_assoc]

private theorem conjugate_cut {U V : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (D L : Matrix ι ι ℂ) (b : ℝ) :
    hs2 (L * (U * D * Vᴴ) - (U * D * Vᴴ) * L - (b : ℂ) • (U * D * Vᴴ)) =
    hs2 ((Uᴴ * L * U) * D - D * (Vᴴ * L * V) - (b : ℂ) • D) := by
  have h1 : U * (Uᴴ * L * U) = L * U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.one_mul]
  have h2 : (Vᴴ * L * V) * Vᴴ = Vᴴ * L := by
    rw [Matrix.mul_assoc, mul_eq_one_comm.mp hV, Matrix.mul_one]
  rw [← hs2_unitaries hU hV ((Uᴴ * L * U) * D - D * (Vᴴ * L * V) - (b : ℂ) • D)]
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    ← Matrix.mul_assoc U (Uᴴ * L * U), h1, Matrix.mul_assoc _ _ Vᴴ,
    ← Matrix.mul_assoc U D (Vᴴ * L * V), Matrix.mul_assoc _ (Vᴴ * L * V), h2,
    Matrix.mul_smul, smul_mul_assoc]
  simp only [Matrix.mul_assoc]

/-- Reflection across the cut removes the bond field without increasing
the average energy of the two reflected trials. -/
theorem cut (C : Matrix ι ι ℂ) :
    ∃ P Q : Matrix ι ι ℂ, P.IsHermitian ∧ Q.IsHermitian ∧
      P * P = C * Cᴴ ∧ Q * Q = Cᴴ * C ∧
      ∀ L : Matrix ι ι ℂ, L.IsHermitian → ∀ b : ℝ,
        hs2 (L * P - P * L) + hs2 (L * Q - Q * L) ≤
          2 * hs2 (L * C - C * L - (b:ℂ) • C) := by
  obtain ⟨U, V, s, hU, hV, hs, rfl⟩ := exists_svd C
  let D := Matrix.diagonal (fun i => (s i : ℂ))
  have hD : D.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst i; simp [D]
    · simp [D, h, Ne.symm h]
  refine ⟨U * D * Uᴴ, V * D * Vᴴ, sandwich_hermitian hD U,
    sandwich_hermitian hD V, ?_, ?_, ?_⟩
  · change _ = U * D * Vᴴ * (U * D * Vᴴ)ᴴ
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, hD.eq]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U * D) Uᴴ U, hU, Matrix.mul_one, Matrix.mul_assoc (U * D) Vᴴ V,
      hV, Matrix.mul_one]
  · change _ = (U * D * Vᴴ)ᴴ * (U * D * Vᴴ)
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, hD.eq]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (V * D) Vᴴ V, hV, Matrix.mul_one, Matrix.mul_assoc (V * D) Uᴴ U,
      hU, Matrix.mul_one]
  · intro L hL b
    have hA : (Uᴴ * L * U).IsHermitian := by
      simpa using sandwich_hermitian hL Uᴴ
    have hB : (Vᴴ * L * V).IsHermitian := by
      simpa using sandwich_hermitian hL Vᴴ
    have h := diagonal_cut hA hB s hs b
    dsimp only at h
    rw [← conjugate_cut hU hV] at h
    have h₁ := conjugate_cut hU hU D L 0
    have h₂ := conjugate_cut hV hV D L 0
    simp only [Complex.ofReal_zero, zero_smul, sub_zero] at h₁ h₂
    rw [h₁, h₂]
    exact h

end Haldane.Model.Field
