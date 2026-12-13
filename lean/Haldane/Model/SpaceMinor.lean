import Haldane.Model.SpaceMinorKernel
import Haldane.Model.MinorStable

/-!
# Neutral-sector comparison for the spatial transfer

A non-leading neutral eigenvalue squared is bounded by the product of the
two neighbouring sector maxima. The proof compares powers of the same
pair of strand rows at every positive integer exponent.
-/
noncomputable section
namespace Haldane.Model
open Matrix Minor Haldane.Stable
open scoped MatrixOrder

variable {L : ℕ} {A B : RealSliceMat L}

private theorem spaceTop_bound (hA : A.PosDef) (hB : B.PosDef)
    (q : Fin (4*L+1)) (i : Fin (Fintype.card (Sector L q))) :
    (spaceSector_pos hA hB q).isHermitian.eigenvalues₀ i ≤ spaceTop hA hB q :=
  (spaceSector_pos hA hB q).isHermitian.eigenvalues₀_antitone
    (Fin.le_def.mpr (Nat.zero_le _))

theorem spaceTop_pos (hA : A.PosDef) (hB : B.PosDef) (q : Fin (4*L+1)) :
    0 < spaceTop hA hB q :=
  ordered_positive (spaceSector_pos hA hB q) _

private theorem spaceKernel_diag (hA : A.PosDef) (hB : B.PosDef)
    (ha : PreservesCharge A) (hb : PreservesCharge B)
    (q : Fin (4*L+1)) (s : Finset (Strands L)) (hs : s.card = q.val) :
    ∃ D : ℝ, ∀ r : ℕ, 0 ≤ (spaceKernel A B r s s).re ∧
      (spaceKernel A B r s s).re ≤ spaceTop hA hB q ^ r * D := by
  refine ⟨∑ i, spaceRow hA hB q s i ^ 2, fun r => ?_⟩
  rw [spaceKernel_gram hA hB ha hb r q s s hs hs, Complex.ofReal_re]
  have hnn (i) := (ordered_positive (spaceSector_pos hA hB q) i).le
  exact ⟨gram_diag_nonneg hnn _ _, gram_diag_le hnn (spaceTop_bound hA hB q) _ _⟩

private theorem spaceRow_ne (hA : A.PosDef) (hB : B.PosDef) (q : Fin (4*L+1))
    (hn : ∀ v : Sector L q → ℝ, v ≠ 0 → spaceSector A B q *ᵥ v = spaceTop hA hB q • v →
      ∀ i, (CFC.sqrt (spaceBlock A q) *ᵥ v) i ≠ 0)
    (s : Finset (Strands L)) (hs : s.card = q.val) :
    spaceRow hA hB q s (firstRank q) ≠ 0 := by
  have hp : occupation (project s) = q := Fin.ext ((occupation_project s).trans hs)
  rw [spaceRow, dite_eq_left hp]
  have H := (spaceSector_pos hA hB q).isHermitian
  exact mul_ne_zero (normalize_pos _).ne' (hn _ (orth_col_ne H (firstRank q))
    (orth_eigenvector H (firstRank q)) ⟨project s,hp⟩)

private theorem spaceRow_independent (hA : A.PosDef) (hB : B.PosDef) (q : Fin (4*L+1))
    (i j : Fin (Fintype.card (Sector L q))) (hij : i ≠ j) :
    ¬ ∃ c : ℝ, ∀ s, s.card = q.val →
      spaceRow hA hB q s j = c * spaceRow hA hB q s i := by
  rintro ⟨c,hc⟩
  have hq : (spaceBlock A q).PosDef := hA.submatrix Subtype.val_injective
  refine orth_col_independent (spaceSector_pos hA hB q).isHermitian (sqrt_isUnit hq) i j hij
    ⟨c, fun a => ?_⟩
  obtain ⟨s, hs⟩ := project_surjective a.val
  have hp : occupation (project s) = q := hs.symm ▸ a.property
  have hx := hc s ((occupation_project s).symm.trans (congrArg Fin.val hp))
  have he : (⟨project s,hp⟩ : Sector L q) = a := Subtype.ext hs
  rw [spaceRow, spaceRow, dite_eq_left hp, dite_eq_left hp, he, mul_left_comm c] at hx
  exact mul_left_cancel₀ (normalize_pos _).ne' hx

theorem space_minor_bound (hL : 2 ≤ L) {A B : RealSliceMat L}
    (hA : A.PosDef) (hB : B.PosDef) (ha : PreservesCharge A) (hb : PreservesCharge B)
    (hs : ∀ r : ℕ, Haldane.Stable.IsStable (V L * (((A*B)^r*A).map Complex.ofReal) * (V L)ᴴ))
    (hn : ∀ v : Sector L (zeroCharge L) → ℝ, v ≠ 0 →
      spaceSector A B (zeroCharge L) *ᵥ v = spaceTop hA hB (zeroCharge L) • v →
      ∀ i, (CFC.sqrt (spaceBlock A (zeroCharge L)) *ᵥ v) i ≠ 0)
    (j : Fin (Fintype.card (Sector L (zeroCharge L)))) (hj : 0 < j.val) :
    (spaceSector_pos hA hB (zeroCharge L)).isHermitian.eigenvalues₀ j ^ 2 ≤
      spaceTop hA hB (oneCharge L hL).rev * spaceTop hA hB (oneCharge L hL) := by
  let q := zeroCharge L
  let hi := oneCharge L hL
  have hnz : firstRank q ≠ j := fun he => hj.ne (congrArg Fin.val he)
  refine ordering (k := q.val) (spaceSector_pos hA hB q).isHermitian.eigenvalues₀
    (spaceRow hA hB q) (ordered_positive (spaceSector_pos hA hB q))
    (firstRank q) j hnz (spaceTop_bound hA hB q)
    (spaceRow_ne hA hB q hn) (spaceRow_independent hA hB q _ _ hnz)
    (mul_pos (spaceTop_pos hA hB hi.rev) (spaceTop_pos hA hB hi)) ?_
  intro s t hsq htq hst hts
  have hq : q.val = 2*L := rfl
  have hh : hi.val = 2*L + 1 := rfl
  have hI : (s ∩ t).card = hi.rev.val := by
    have := Finset.card_sdiff_add_card_inter s t
    have := Fin.rev_add_cast hi
    omega
  have hU : (s ∪ t).card = hi.val := by
    have := Finset.card_sdiff_add_card s t
    omega
  obtain ⟨C, hc⟩ := spaceKernel_diag hA hB ha hb hi.rev (s ∩ t) hI
  obtain ⟨D, hd⟩ := spaceKernel_diag hA hB ha hb hi (s ∪ t) hU
  refine ⟨C*D, fun r _ =>
    ⟨(spaceKernel A B r (s ∩ t) (s ∩ t)).re * (spaceKernel A B r (s ∪ t) (s ∪ t)).re,
      mul_nonneg (hc r).1 (hd r).1, ?_, ?_⟩⟩
  · rw [mul_pow, mul_mul_mul_comm (spaceTop _ _ _ ^ r)]
    exact mul_le_mul (hc r).2 (hd r).2 (hd r).1 ((hc r).1.trans (hc r).2)
  · have h := exchange_det (D := spaceKernel A B r) (hs r)
      (spaceKernel_off ha hb r) (spaceKernel_symm hA hB r) (spaceKernel_real A B r) hst hts
    rw [spaceKernel_gram hA hB ha hb r q s s hsq hsq,
      spaceKernel_gram hA hB ha hb r q t t htq htq,
      spaceKernel_gram hA hB ha hb r q s t hsq htq] at h
    simpa only [Complex.ofReal_re] using h

end Haldane.Model
