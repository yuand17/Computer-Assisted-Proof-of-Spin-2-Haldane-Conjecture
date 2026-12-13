import Haldane.Bounds.TrialSectorProjection

/-! An integer-weight spin ladder meets the zero sector at every energy.
No decomposition into irreducible representations or degeneracy
assumption is needed. -/

namespace Haldane.Bounds

open Matrix
open scoped ComplexOrder

section
variable {ι : Type} [Fintype ι]

private theorem ladder_commute {H B : Matrix ι ι ℂ} {e : ℂ} {w : ι → ℂ}
    (hc : H * B = B * H) (he : H *ᵥ w = e • w) :
    H *ᵥ (B *ᵥ w) = e • (B *ᵥ w) := by
  rw [mulVec_mulVec, hc, ← mulVec_mulVec, he, mulVec_smul]

private theorem ladder_norm (A : Matrix ι ι ℂ) (w : ι → ℂ) :
    star w ⬝ᵥ ((Aᴴ * A) *ᵥ w) = star (A *ᵥ w) ⬝ᵥ (A *ᵥ w) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- At positive weight the lowered vector is nonzero, and at negative
weight the raised vector is nonzero. The difference of their squared
norms fixes both signs without an eigenvector normalization. -/
theorem ladder_nonzero {A Z : Matrix ι ι ℂ} {m : ℤ} {w : ι → ℂ}
    (hAL : A * Aᴴ - Aᴴ * A = (2 : ℂ) • Z) (hw : w ≠ 0)
    (hz : Z *ᵥ w = (m : ℂ) • w) :
    (0 < m → Aᴴ *ᵥ w ≠ 0) ∧ (m < 0 → A *ᵥ w ≠ 0) := by
  have h : star w ⬝ᵥ ((A * Aᴴ - Aᴴ * A) *ᵥ w) = star w ⬝ᵥ (((2 : ℂ) • Z) *ᵥ w) :=
    congrArg (fun B : Matrix ι ι ℂ ↦ star w ⬝ᵥ (B *ᵥ w)) hAL
  have hl := ladder_norm Aᴴ w
  rw [conjTranspose_conjTranspose] at hl
  rw [sub_mulVec, dotProduct_sub, hl, ladder_norm, smul_mulVec, hz,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hp := dotProduct_star_self_pos_iff.mpr hw
  constructor
  · intro hm hnull
    have hm' : (0 : ℂ) < m := by exact_mod_cast hm
    have hh := mul_pos (show (0 : ℂ) < 2 by norm_num) (mul_pos hm' hp)
    rw [← h, hnull, dotProduct_zero, zero_sub] at hh
    exact (not_lt_of_ge (neg_nonpos.mpr (dotProduct_star_self_nonneg _))) hh
  · intro hm hnull
    have hm' : (m : ℂ) < 0 := by exact_mod_cast hm
    have hh := mul_neg_of_pos_of_neg (show (0 : ℂ) < 2 by norm_num)
      (mul_neg_of_neg_of_pos hm' hp)
    rw [← h, hnull, dotProduct_zero, sub_zero] at hh
    exact (not_lt_of_ge (dotProduct_star_self_nonneg _)) hh

private theorem ladder_raise {Z A : Matrix ι ι ℂ} {m : ℤ} {w : ι → ℂ}
    (hc : Z * A - A * Z = A) (hz : Z *ᵥ w = (m : ℂ) • w) :
    Z *ᵥ (A *ᵥ w) = ((m + 1 : ℤ) : ℂ) • (A *ᵥ w) := by
  rw [mulVec_mulVec, sub_eq_iff_eq_add.mp hc, add_mulVec, ← mulVec_mulVec,
    hz, mulVec_smul, Int.cast_add, Int.cast_one, add_smul, one_smul, add_comm]

private theorem ladder_lower {Z B : Matrix ι ι ℂ} {m : ℤ} {w : ι → ℂ}
    (hc : Z * B - B * Z = -B) (hz : Z *ᵥ w = (m : ℂ) • w) :
    Z *ᵥ (B *ᵥ w) = ((m - 1 : ℤ) : ℂ) • (B *ᵥ w) := by
  rw [mulVec_mulVec, sub_eq_iff_eq_add.mp hc, add_mulVec, neg_mulVec, ← mulVec_mulVec,
    hz, mulVec_smul, Int.cast_sub, Int.cast_one, sub_smul, one_smul, sub_eq_add_neg, add_comm]

end

/-- Every eigenvalue of a Hamiltonian commuting with an integer-weight
spin ladder occurs on a vector supported entirely in the zero sector. -/
theorem ladder_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (H Z A : Matrix ι ι ℂ) (q : ι → ℤ)
    (hZ : Z = Matrix.diagonal (fun i ↦ (q i : ℂ)))
    (hHZ : H * Z = Z * H) (hHA : H * A = A * H) (hHL : H * Aᴴ = Aᴴ * H)
    (hZA : Z * A - A * Z = A) (hZL : Z * Aᴴ - Aᴴ * Z = -Aᴴ)
    (hAL : A * Aᴴ - Aᴴ * A = (2 : ℂ) • Z)
    (e : ℂ) (v : ι → ℂ) (hv : v ≠ 0) (he : H *ᵥ v = e • v) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ H *ᵥ w = e • w ∧ ∀ i, q i ≠ 0 → w i = 0 := by
  have descend (n : ℕ) (m : ℤ) (hm : m.natAbs ≤ n) (w : ι → ℂ) (hw : w ≠ 0)
      (hH : H *ᵥ w = e • w) (hz : Z *ᵥ w = (m : ℂ) • w) :
      ∃ u : ι → ℂ, u ≠ 0 ∧ H *ᵥ u = e • u ∧ Z *ᵥ u = 0 := by
    induction n generalizing m w with
    | zero =>
      have : m = 0 := by omega
      exact ⟨w, hw, hH, by simpa [this] using hz⟩
    | succ n ih =>
      obtain ⟨hl, ha⟩ := ladder_nonzero hAL hw hz
      rcases lt_trichotomy m 0 with hneg | hzero | hpos
      · exact ih (m + 1) (by omega) _ (ha hneg) (ladder_commute hHA hH) (ladder_raise hZA hz)
      · exact ⟨w, hw, hH, by simpa [hzero] using hz⟩
      · exact ih (m - 1) (by omega) _ (hl hpos) (ladder_commute hHL hH) (ladder_lower hZL hz)
  obtain ⟨m, w, hw, hH, hz⟩ := ladder_projection H Z q hZ hHZ e v hv he
  obtain ⟨u, hu, he', hzero⟩ := descend m.natAbs m le_rfl w hw hH hz
  exact ⟨u, hu, he', ladder_support Z q hZ u hzero⟩

end Haldane.Bounds
