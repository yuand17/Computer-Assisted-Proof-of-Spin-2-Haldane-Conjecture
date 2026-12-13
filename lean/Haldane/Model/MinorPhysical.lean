import Haldane.Model.MinorGram
import Haldane.Model.MinorStable

/-! Sector ordering on the spin-two ring. The two minors are evaluated
at the same strand rows for every positive integer inverse temperature.
The sign change itself is confined to the hypothesis about the symbol. -/
noncomputable section
namespace Haldane.Model.Minor
open Haldane.Stable

variable {L : ℕ}

/-- A diagonal bound for every power, at a fixed strand subset. -/
private theorem kernel_diag (hL : 2 ≤ L) (sign : (Fin L → Fin 5) → ℝ)
    (q : Fin (4*L+1)) (s : Finset (Strands L)) (hs : s.card = q.val) :
    ∃ D : ℝ, ∀ r : ℕ, 0 ≤ (kernel L r sign s s).re ∧
      (kernel L r sign s s).re ≤ Real.exp (-blockBottom L q) ^ r * D := by
  refine ⟨∑ i, row q sign s i ^ 2, fun r => ?_⟩
  rw [kernel_gram hL r sign q s s hs hs, Complex.ofReal_re]
  have hnn (i) := (heatWeight_pos q i).le
  exact ⟨gram_diag_nonneg hnn _ _, gram_diag_le hnn (heatWeight_top q) _ _⟩

/-- At any interior occupation, every energy other than the last entry
of the descending list lies above the average of the two adjacent bottoms. -/
theorem sector_ordering (hL : 2 ≤ L) (he : Even L)
    (sign : (Fin L → Fin 5) → ℝ) (hn : ∀ σ, sign σ ≠ 0)
    (stable : ∀ r : ℕ, 0 < r → IsStable (kernel L r sign))
    (lo q hi : Fin (4*L+1)) (hl : lo.val + 1 = q.val) (hh : q.val + 1 = hi.val)
    (j : Idx L q) (hj : j.val + 1 < Fintype.card (Sector L q)) :
    (blockBottom L lo + blockBottom L hi) / 2 ≤
      (magneticBlock_isHermitian L q).eigenvalues₀ j := by
  have hnz : lastIndex L q ≠ j := by
    intro h
    have eq := congrArg Fin.val h
    unfold lastIndex at eq
    dsimp at eq
    omega
  refine sector_energy (ordering (k := q.val) (heatWeight q) (row q sign) (heatWeight_pos q)
    (lastIndex L q) j hnz (heatWeight_top q) (row_ne hL he q sign hn)
    (row_independent q sign hn _ _ hnz) (by positivity) ?_)
  intro s t hs ht hst hts
  have hI : (s ∩ t).card = lo.val := by
    have := Finset.card_sdiff_add_card_inter s t
    omega
  have hU : (s ∪ t).card = hi.val := by
    have := Finset.card_sdiff_add_card s t
    omega
  obtain ⟨A, ha⟩ := kernel_diag hL sign lo (s ∩ t) hI
  obtain ⟨B, hb⟩ := kernel_diag hL sign hi (s ∪ t) hU
  refine ⟨A*B, fun r hr =>
    ⟨(kernel L r sign (s ∩ t) (s ∩ t)).re * (kernel L r sign (s ∪ t) (s ∪ t)).re,
      mul_nonneg (ha r).1 (hb r).1, ?_, ?_⟩⟩
  · rw [mul_pow, mul_mul_mul_comm (Real.exp _ ^ r)]
    exact mul_le_mul (ha r).2 (hb r).2 (hb r).1 ((ha r).1.trans (ha r).2)
  · have h := exchange_det (stable r hr) (kernel_off hL r sign) (kernel_symm hL r sign)
      (kernel_real hL r sign) hst hts
    rw [kernel_gram hL r sign q s s hs hs, kernel_gram hL r sign q t t ht ht,
      kernel_gram hL r sign q s t hs ht] at h
    simpa only [Complex.ofReal_re] using h

/-- The charge-reversal symmetry makes the neutral-sector bound a
comparison with charge one alone. -/
theorem neutral_ordering (hL : 2 ≤ L) (he : Even L)
    (stable : ∀ r : ℕ, 0 < r → IsStable (kernel L r subSign)) :
    NeutralComparison L hL := by
  have hn (σ : Fin L → Fin 5) : subSign σ ≠ 0 := by
    intro h
    have hsq := subSign_sq σ
    simp [h] at hsq
  have hlo : (oneCharge L hL).rev.val + 1 = (zeroCharge L).val := by
    have h := Fin.rev_add_cast (oneCharge L hL)
    rw [show (oneCharge L hL).val = 2*L+1 by rfl] at h
    rw [show (zeroCharge L).val = 2*L by rfl]
    omega
  intro i hi
  have h := sector_ordering hL he subSign hn stable (oneCharge L hL).rev
    (zeroCharge L) (oneCharge L hL) hlo rfl i hi
  rw [blockBottom_rev] at h
  linarith only [h]

end Haldane.Model.Minor
