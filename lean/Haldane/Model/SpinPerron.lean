import Mathlib.Analysis.Matrix.PosDef

/-!
# Perron argument for a signed real Hamiltonian block

If a diagonal change of signs makes off-diagonal entries nonpositive,
taking the componentwise absolute value in that gauge can only lower the
energy. At the spectral minimum it must leave the energy unchanged. On
a connected block, a zero component of this new eigenvector propagates
to every vertex. The same observation also proves simplicity.
-/
namespace Haldane.Model
open Matrix Unitary
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

private theorem shifted_psd (hA : A.IsHermitian) {e : ℝ}
    (hmin : ∀ i, e ≤ hA.eigenvalues i) : (A - e • (1 : Matrix ι ι ℝ)).PosSemidef := by
  let U := hA.eigenvectorUnitary
  have h : (diagonal (fun i ↦ hA.eigenvalues i - e)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (hmin i)
  have hh : A = (U : Matrix ι ι ℝ) * diagonal hA.eigenvalues * (U : Matrix ι ι ℝ)ᴴ := by
    simpa only [conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have he : diagonal (fun _ : ι ↦ e) = e • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hU : (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᴴ = 1 := U.property.2
  have hconj := h.mul_mul_conjTranspose_same (U : Matrix ι ι ℝ)
  rw [← diagonal_sub hA.eigenvalues (fun _ ↦ e), he, Matrix.mul_sub, Matrix.sub_mul,
    ← hh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU] at hconj
  exact hconj

private theorem signed_abs_le (a s t x y : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (ha : s * a * t ≤ 0) :
    s * |x| * (a * (t * |y|)) ≤ x * (a * y) := by
  have hst : s * x * (t * y) ≤ |x| * |y| := by
    refine (le_abs_self _).trans_eq ?_
    have hs' : |s| = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
    have ht' : |t| = 1 := by rcases sq_eq_one_iff.mp ht with rfl | rfl <;> simp
    simp only [abs_mul, hs', ht', one_mul]
  calc
    _ = (s * a * t) * (|x| * |y|) := by ring
    _ ≤ (s * a * t) * (s * x * (t * y)) := mul_le_mul_of_nonpos_left hst ha
    _ = s^2 * t^2 * (x * (a * y)) := by ring
    _ = _ := by rw [hs, ht, one_mul, one_mul]

private theorem signed_form_le (B : Matrix ι ι ℝ) (s : ι → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (hoff : ∀ i j, i ≠ j → s i * B i j * s j ≤ 0)
    (v : ι → ℝ) :
    let w := fun i ↦ s i * |v i|
    star w ⬝ᵥ (B *ᵥ w) ≤ star v ⬝ᵥ (B *ᵥ v) := by
  dsimp only
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst j
    apply le_of_eq
    calc
      _ = s i ^ 2 * B i i * |v i| ^ 2 := by ring
      _ = _ := by rw [hs, sq_abs]; ring
  · exact signed_abs_le _ _ _ _ _ (hs i) (hs j) (hoff i j hij)

/-- Absolute values in the signed basis give another minimizing eigenvector. -/
theorem perron_abs (hA : A.IsHermitian) {e : ℝ} (hmin : ∀ i, e ≤ hA.eigenvalues i)
    (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → s i * A i j * s j ≤ 0)
    (v : ι → ℝ) (hev : A *ᵥ v = e • v) :
    A *ᵥ (fun i ↦ s i * |v i|) = e • (fun i ↦ s i * |v i|) := by
  let B := A - e • (1 : Matrix ι ι ℝ)
  let w := fun i ↦ s i * |v i|
  have hb : B.PosSemidef := shifted_psd hA hmin
  have hz : B *ᵥ v = 0 := by simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, hev]
  have hoff' : ∀ i j, i ≠ j → s i * B i j * s j ≤ 0 := by
    intro i j hij
    simpa [B, Matrix.one_apply, hij] using hoff i j hij
  have hle : star w ⬝ᵥ (B *ᵥ w) ≤ star v ⬝ᵥ (B *ᵥ v) :=
    signed_form_le B s hs hoff' v
  rw [hz, dotProduct_zero] at hle
  have hzero := hb.dotProduct_mulVec_zero_iff.mp (hle.antisymm (hb.dotProduct_mulVec_nonneg w))
  unfold B at hzero
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at hzero
  exact hzero

/-- The support of every real ground-state eigenvector is the full connected block. -/
theorem perron_nonzero (hA : A.IsHermitian) {e : ℝ} (hmin : ∀ i, e ≤ hA.eigenvalues i)
    (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → s i * A i j * s j ≤ 0)
    (hconn : ∀ P : ι → Prop, (∀ i j, A i j ≠ 0 → P i → P j) → (∃ i, P i) → ∀ i, P i)
    (v : ι → ℝ) (hv : v ≠ 0) (hev : A *ᵥ v = e • v) : ∀ i, v i ≠ 0 := by
  have hsig (i : ι) : s i ≠ 0 := fun h => by simpa [h] using hs i
  have hw := perron_abs hA hmin s hs hoff v hev
  intro i hi
  apply hv
  funext k
  refine hconn (fun j ↦ v j = 0) ?_ ⟨i, hi⟩ k
  intro a b hab ha
  have row := congrFun hw a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ha, abs_zero,
    mul_zero] at row
  have total : ∑ j, s a * (A a j * (s j * |v j|)) = 0 := by
    rw [← Finset.mul_sum, row, mul_zero]
  have hn (j : ι) (_ : j ∈ Finset.univ) : s a * (A a j * (s j * |v j|)) ≤ 0 := by
    by_cases heq : a = j
    · subst j; simp [ha]
    · rw [← mul_assoc, ← mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (hoff a j heq) (abs_nonneg _)
  have hb := (Finset.sum_eq_zero_iff_of_nonpos hn).mp total b (Finset.mem_univ _)
  simpa [hsig a, hsig b, hab] using hb

theorem perron_positive (hA : A.IsHermitian) {e : ℝ} (hmin : ∀ i, e ≤ hA.eigenvalues i)
    (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → s i * A i j * s j ≤ 0)
    (hconn : ∀ P : ι → Prop, (∀ i j, A i j ≠ 0 → P i → P j) → (∃ i, P i) → ∀ i, P i)
    (v : ι → ℝ) (hv : v ≠ 0) (hev : A *ᵥ v = e • v) :
    ∃ w : ι → ℝ, A *ᵥ w = e • w ∧ ∀ i, 0 < s i * w i := by
  refine ⟨_, perron_abs hA hmin s hs hoff v hev, fun i ↦ ?_⟩
  rw [← mul_assoc, ← sq, hs, one_mul]
  exact abs_pos.mpr (perron_nonzero hA hmin s hs hoff hconn v hv hev i)

/-- Subtract a multiple to cancel one component. Full support forces
the resulting ground eigenvector to vanish identically. -/
theorem perron_simple (hA : A.IsHermitian) {e : ℝ} (hmin : ∀ i, e ≤ hA.eigenvalues i)
    (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → s i * A i j * s j ≤ 0)
    (hconn : ∀ P : ι → Prop, (∀ i j, A i j ≠ 0 → P i → P j) → (∃ i, P i) → ∀ i, P i)
    (v w : ι → ℝ) (hv : v ≠ 0) (hev : A *ᵥ v = e • v) (hew : A *ᵥ w = e • w) :
    ∃ z : ℝ, w = z • v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let z := w i / v i
  refine ⟨z, ?_⟩
  by_contra hne
  have h : A *ᵥ (w - z • v) = e • (w - z • v) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hev, hew, smul_sub, smul_comm z e]
  apply perron_nonzero hA hmin s hs hoff hconn _ (sub_ne_zero.mpr hne) h i
  simp [z, div_mul_cancel₀ _ hi]

end Haldane.Model
