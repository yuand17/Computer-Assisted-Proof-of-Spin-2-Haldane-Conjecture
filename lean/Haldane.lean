import Haldane.Uniform
import Haldane.SpinTwo
import Haldane.Model.MinorComplete
import Haldane.Model.SpinField
import Haldane.Model.SpaceTrace

/-!
# A uniform lower bound for the full first gap of the spin-two Heisenberg ring

The main theorem is `Haldane.Model.periodic_gap`. The model fixes all local
spin matrices, bonds and boundary conditions. The only hypotheses besides
positive exchange are three finite inequalities. The intermediate theorem
`SpinTwo.gap_from_three_bounds` separates the scalar iteration from the
two spectral constructions.
-/
namespace Haldane

namespace SpinTwo

/-- The recursive implication in physical units, with a strict margin
uniform over the complete set of even periodic lengths. -/
theorem periodic_gap {J : ℝ} {E : Levels} (hJ : 0 < J) (h : PhysicalOrder J E) (s : SpaceTrace J E)
    (I : Inputs (data J E)) :
    J/120000 < sInf ((fun n => E n 1 - E n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}) := by
  obtain ⟨b, hb, hall⟩ := uniform_margin (spectra hJ h s) I
  have hJb : J/120000 < b*J := by
    simpa only [div_mul_eq_mul_div, one_mul] using mul_lt_mul_of_pos_right hb hJ
  refine hJb.trans_le (le_csInf ⟨E 4 1 - E 4 0, 4, ?_, rfl⟩ ?_)
  · norm_num [Nat.even_iff]
  · rintro _ ⟨n, hn, rfl⟩
    exact (le_div_iff₀ hJ).mp (hall n hn)

private theorem trace_eq (J : ℝ) (E : Levels) : (data J E).F = shiftedTrace J E := rfl

/-- The four-branch schedule with the finite inputs written out. The shift K
is applied once per site. The inequalities use total energies in units of J.
The conclusion is the infimum of full gaps in the original energy units. -/
theorem gap_from_three_bounds {J : ℝ} {E : Levels} (hJ : 0 < J)
    (order : PhysicalOrder J E) (space : SpaceTrace J E)
    (heat : shiftedTrace J E 296 (23/4) ≤ 4800)
    (lo296 : -1/4440 ≤ E 296 0 / J + 296*K)
    (hi4736 : E 4736 0 / J + 4736*K ≤ 0) :
    J/120000 < sInf ((fun n => E n 1 - E n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}) := by
  apply periodic_gap hJ order space
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_eq]
    exact heat
  · change -(E 296 0 / J) - (↑(296 : ℕ) : ℝ)*K ≤ 1/4440
    push_cast
    linarith only [lo296]
  · change 0 ≤ -(E 4736 0 / J) - (↑(4736 : ℕ) : ℝ)*K
    push_cast
    linarith only [hi4736]

end SpinTwo

namespace Model

/-- Spin-two ordering and the fixed-size gap estimate on the full Hilbert space. -/
theorem physical_order : SpinTwo.PhysicalOrder 1 (levels model) :=
  physicalOrder_of_neutral fun _ hn =>
    Minor.neutral_unconditional (by have := hn.1; omega) hn.2

/-- Three finite inequalities imply a strict common lower bound on the infimum
of the full periodic gaps. The input energies are in exchange units. The
conclusion uses the two lowest eigenvalues of the Hamiltonian at coupling J,
ordered with multiplicity. The ground-state shift K is 4.761248216. -/
theorem periodic_gap {J : ℝ} (hJ : 0 < J)
    (heat : SpinTwo.shiftedTrace 1 (levels model) 296 (23/4) ≤ 4800)
    (lo296 : -1/4440 ≤ levels model 296 0 + 296*SpinTwo.K)
    (hi4736 : levels model 4736 0 + 4736*SpinTwo.K ≤ 0) :
    J/120000 < sInf ((fun n => physicalLevels model J n 1 - physicalLevels model J n 0) ''
      {n : ℕ | 4 ≤ n ∧ Even n}) := by
  obtain ⟨space⟩ := space_trace
  apply physical_gap_inf model hJ
  apply SpinTwo.gap_from_three_bounds (by norm_num : (0:ℝ) < 1) physical_order space heat
  · simpa only [div_one] using lo296
  · simpa only [div_one] using hi4736

/-- Equivalent formulation using the matrix Gibbs trace and a common margin.
For each length there is a single lowest index in the full eigenvalue list.
Every other index is separated from it by more than the same constant c. -/
theorem uniform_full_gap {J : ℝ} (hJ : 0 < J)
    (heat : Real.exp (-(23/4) * (296 * SpinTwo.K)) * model.partitionFunction 296 (23/4) ≤ 4800)
    (lo296 : -1/4440 ≤ levels model 296 0 + 296*SpinTwo.K)
    (hi4736 : levels model 4736 0 + 4736*SpinTwo.K ≤ 0) :
    ∃ c : ℝ, J/120000 < c ∧ ∀ n : ℕ, 4 ≤ n → Even n →
      ∃ g, ∀ i, i ≠ g → J * model.spectrum n g + c < J * model.spectrum n i := by
  have ht : SpinTwo.shiftedTrace 1 (levels model) 296 (23/4) ≤ 4800 := by
    rw [shiftedTrace_eq]
    simpa only [Nat.cast_ofNat] using heat
  obtain ⟨c, hc, h'⟩ := exists_between (periodic_gap hJ ht lo296 hi4736)
  have hb : BddBelow ((fun n => physicalLevels model J n 1 - physicalLevels model J n 0) ''
      {n : ℕ | 4 ≤ n ∧ Even n}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    change 0 ≤ physicalLevels model J n 1 - physicalLevels model J n 0
    rw [physicalLevels_eq model hJ, physicalLevels_eq model hJ, ← mul_sub]
    exact mul_nonneg hJ.le (le_trans (by positivity : (0:ℝ) ≤ 2 * 1 / n) (physical_order.floor hn))
  refine ⟨c, hc, fun n hn he => ?_⟩
  have hgap : c < physicalLevels model J n 1 - physicalLevels model J n 0 :=
    h'.trans_le (csInf_le hb ⟨n, ⟨hn, he⟩, rfl⟩)
  rw [physicalLevels_eq model hJ, physicalLevels_eq model hJ, ← mul_sub, mul_comm] at hgap
  obtain ⟨g, hg⟩ := (gapGT_iff model (by omega : 0 < n)).mpr ((div_lt_iff₀ hJ).mpr hgap)
  refine ⟨g, fun i hi => ?_⟩
  simpa only [mul_add, mul_div_cancel₀ _ hJ.ne'] using mul_lt_mul_of_pos_left (hg i hi) hJ

end Model
end Haldane
