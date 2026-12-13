import Haldane.Model.MinorTransfer
import Haldane.Model.MinorMaximum
import Haldane.Model.MinorPositive

/-!
# Positivity and simplicity at the top of the two-layer transfer

The map v ↦ √A v carries eigenvectors of the symmetric transfer to
eigenvectors of A B. The weighted Perron argument then applies on the
original coordinates, where A and B have nonnegative entries.
-/
namespace Haldane.Model.Minor
open Matrix
open scoped MatrixOrder

variable {α : Type} [Fintype α] [DecidableEq α] {A B : Matrix α α ℝ}

theorem transfer_sign (hA : A.PosDef) (hB : B.PosDef)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hc : ∀ P : α → Prop, (∀ i j, (A * B) i j ≠ 0 → P j → P i) → (∃ i, P i) → ∀ i, P i)
    {l : ℝ} (hmax : ∀ i, (transfer_pos hA hB).isHermitian.eigenvalues i ≤ l)
    (v : α → ℝ) (hv : v ≠ 0) (he : transfer A B *ᵥ v = l • v) :
    (∀ i, 0 < (CFC.sqrt A *ᵥ v) i) ∨ (∀ i, (CFC.sqrt A *ᵥ v) i < 0) := by
  have hn (i j : α) : 0 ≤ (A * B) i j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ha i k) (hb k j)
  have hbound := sandwich_max hA hB (spectral_max _ hmax)
  rw [Matrix.mul_assoc B A B] at hbound
  have hu := (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  have hu' : CFC.sqrt A *ᵥ v ≠ 0 := by
    rw [← Matrix.mulVec_zero (CFC.sqrt A)]
    exact (Matrix.mulVec_injective_of_isUnit hu).ne hv
  refine weighted_sign hB hb hn hc hbound _ hu' ?_
  rw [← Matrix.mulVec_smul, ← he, mulVec_mulVec, mulVec_mulVec, transfer,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

theorem transfer_perron (hA : A.PosDef) (hB : B.PosDef)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hc : ∀ P : α → Prop, (∀ i j, (A * B) i j ≠ 0 → P j → P i) → (∃ i, P i) → ∀ i, P i)
    {l : ℝ} (hmax : ∀ i, (transfer_pos hA hB).isHermitian.eigenvalues i ≤ l)
    (v : α → ℝ) (hv : v ≠ 0) (he : transfer A B *ᵥ v = l • v) :
    ∀ i, (CFC.sqrt A *ᵥ v) i ≠ 0 := by
  rcases transfer_sign hA hB ha hb hc hmax v hv he with hp | hn
  · exact fun i => (hp i).ne'
  · exact fun i => (hn i).ne

theorem transfer_positive (hA : A.PosDef) (hB : B.PosDef)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hc : ∀ P : α → Prop, (∀ i j, (A * B) i j ≠ 0 → P j → P i) → (∃ i, P i) → ∀ i, P i)
    {l : ℝ} (hmax : ∀ i, (transfer_pos hA hB).isHermitian.eigenvalues i ≤ l)
    (v : α → ℝ) (hv : v ≠ 0) (he : transfer A B *ᵥ v = l • v) :
    ∃ u : α → ℝ, u ≠ 0 ∧ transfer A B *ᵥ u = l • u ∧ ∀ i, 0 < (CFC.sqrt A *ᵥ u) i := by
  rcases transfer_sign hA hB ha hb hc hmax v hv he with hp | hn
  · exact ⟨v, hv, he, hp⟩
  · refine ⟨-v, neg_ne_zero.mpr hv, ?_, ?_⟩
    · rw [mulVec_neg, he, smul_neg]
    · rw [mulVec_neg]
      exact fun i => neg_pos.mpr (hn i)

/-- Full support rules out two linearly independent top eigenvectors:
subtract a multiple which cancels one image coordinate. -/
theorem transfer_simple (hA : A.PosDef) (hB : B.PosDef)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hc : ∀ P : α → Prop, (∀ i j, (A * B) i j ≠ 0 → P j → P i) → (∃ i, P i) → ∀ i, P i)
    {l : ℝ} (hmax : ∀ i, (transfer_pos hA hB).isHermitian.eigenvalues i ≤ l)
    (v u : α → ℝ) (hv : v ≠ 0) (he : transfer A B *ᵥ v = l • v)
    (hu : transfer A B *ᵥ u = l • u) : ∃ c : ℝ, u = c • v := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hv
  have hi := transfer_perron hA hB ha hb hc hmax v hv he i
  let c := (CFC.sqrt A *ᵥ u) i / (CFC.sqrt A *ᵥ v) i
  refine ⟨c, ?_⟩
  by_contra hne
  have h : transfer A B *ᵥ (u - c • v) = l • (u - c • v) := by
    rw [mulVec_sub, mulVec_smul, hu, he, smul_sub, smul_comm c l]
  apply transfer_perron hA hB ha hb hc hmax _ (sub_ne_zero.mpr hne) h i
  rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm

end Haldane.Model.Minor
