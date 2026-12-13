import Haldane.Model.StableMinor
import Haldane.Model.MinorHessian

/-!
# Stable symbols yield adjacent principal-minor estimates

Two adjacent sets uniquely determine the two unfrozen strands. Passing
from the set difference to the four-variable slice gives the sign of
its Hessian determinant without any strict spectral hypotheses.
-/
namespace Haldane.Model.Minor
open Finset Haldane.Stable
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem exchange_indices {s t : Finset ι} (hst : (s \ t).card = 1)
    (hts : (t \ s).card = 1) :
    ∃ i j : ι, i ∉ s ∩ t ∧ j ∉ s ∩ t ∧ i ≠ j ∧
      insert i (s ∩ t) = s ∧ insert j (s ∩ t) = t ∧ insert i t = s ∪ t := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hst
  obtain ⟨j, hj⟩ := card_eq_one.mp hts
  have his := mem_sdiff.mp (show i ∈ s \ t by rw [hi]; simp)
  have hjt := mem_sdiff.mp (show j ∈ t \ s by rw [hj]; simp)
  refine ⟨i, j, fun h => his.2 (mem_inter.mp h).2, fun h => hjt.2 (mem_inter.mp h).1,
    fun h => his.2 (h.symm ▸ hjt.1), ?_, ?_, ?_⟩
  · simpa [hi] using sdiff_union_inter s t
  · simpa [hj, inter_comm t s] using sdiff_union_inter t s
  · ext k
    have hk := mem_sdiff (a := k) (s := s) (t := t)
    rw [hi, mem_singleton] at hk
    simp only [mem_insert, mem_union, hk]
    tauto

theorem exchange_det {D : Matrix (Finset ι) (Finset ι) ℂ} (hD : IsStable D)
    (hc : ∀ s t, s.card ≠ t.card → D s t = 0)
    (hm : ∀ s t, D s t = D t s) (hr : ∀ s t, (D s t).im = 0)
    {s t : Finset ι} (hst : (s \ t).card = 1) (hts : (t \ s).card = 1) :
    ((D (s ∩ t) (s ∩ t)).re * (D (s ∪ t) (s ∪ t)).re -
      (D s s).re * (D t t).re - (D s t).re^2)^2 -
      4*((D s s).re * (D t t).re)*(D s t).re^2 ≤ 0 := by
  obtain ⟨i, j, hi, hj, hij, hs, ht, hu⟩ := exchange_indices hst hts
  simpa only [hs, ht, hu] using det_nonpos hD hc hm hr hi hj hij

/-- The Hessian sign directly from the symbol, with no appeal to a
separate theorem on the inertia of stable quadratics. -/
theorem hessian_nonpos {D : Matrix (Finset ι) (Finset ι) ℂ} (hD : IsStable D)
    (hc : ∀ s t, s.card ≠ t.card → D s t = 0)
    (hm : ∀ s t, D s t = D t s) (hr : ∀ s t, (D s t).im = 0)
    {s t : Finset ι} (hst : (s \ t).card = 1) (hts : (t \ s).card = 1) :
    (hessian (D (s ∩ t) (s ∩ t)).re (D (s ∪ t) (s ∪ t)).re
      (D s s).re (D t t).re (D s t).re).det ≤ 0 := by
  rw [hessian_det]
  exact exchange_det hD hc hm hr hst hts

end Haldane.Model.Minor
