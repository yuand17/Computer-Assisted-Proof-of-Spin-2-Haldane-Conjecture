import Haldane.SpinTwo
import Haldane.Model.MinorComplete
import Haldane.Model.SpinField
import Haldane.Model.SpaceTrace

/-!
# A uniform lower bound for the full first gap of the spin-two Heisenberg ring

The main theorem is `Haldane.Model.periodic_gap`. The model fixes all local
spin matrices, bonds and boundary conditions. The only hypotheses besides
positive exchange are four finite inequalities. The intermediate theorem
`SpinTwo.gap_from_four_bounds` separates the scalar iteration from the
two spectral constructions.
-/
namespace Haldane

namespace SpinTwo

private theorem trace_eq (J : ℝ) (E : Levels) : (data J E).F = shiftedTrace J E := rfl

/-- The sharp schedule with the finite inputs written out. The shift K
is applied once per site. The inequalities use total energies in units of J.
The conclusion is the infimum of full gaps in the original energy units. -/
theorem gap_from_four_bounds {J : ℝ} {E : Levels} (hJ : 0 < J)
    (order : PhysicalOrder J E) (space : SpaceTrace J E)
    (heat : shiftedTrace J E 224 8 ≤ 67.3)
    (lo224 : -0.00132 ≤ E 224 0 / J + 224*K)
    (lo312 : -0.000261 ≤ E 312 0 / J + 312*K)
    (hi2496 : E 2496 0 / J + 2496*K ≤ 0) :
    J/6200 < sInf ((fun n => E n 1 - E n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}) := by
  apply periodic_gap hJ order space
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trace_eq]
    exact heat
  · change -(E 224 0 / J) - (↑(224 : ℕ) : ℝ)*K ≤ 0.00132
    push_cast
    linarith only [lo224]
  · change -(E 312 0 / J) - (↑(312 : ℕ) : ℝ)*K ≤ 0.000261
    push_cast
    linarith only [lo312]
  · change 0 ≤ -(E 2496 0 / J) - (↑(2496 : ℕ) : ℝ)*K
    push_cast
    linarith only [hi2496]

end SpinTwo

namespace Model

/-- Spin-two ordering and the fixed-size gap estimate on the full Hilbert space. -/
theorem physical_order : SpinTwo.PhysicalOrder 1 (levels model) :=
  physicalOrder_of_neutral fun _ hn =>
    Minor.neutral_unconditional (by have := hn.1; omega) hn.2

/-- Four finite inequalities imply a strict common lower bound on the infimum
of the full periodic gaps. The input energies are in exchange units. The
conclusion uses the two lowest eigenvalues of the Hamiltonian at coupling J,
ordered with multiplicity. The ground-state shift K is 4.76124821542906. -/
theorem periodic_gap {J : ℝ} (hJ : 0 < J)
    (heat : SpinTwo.shiftedTrace 1 (levels model) 224 8 ≤ 67.3)
    (lo224 : -0.00132 ≤ levels model 224 0 + 224*SpinTwo.K)
    (lo312 : -0.000261 ≤ levels model 312 0 + 312*SpinTwo.K)
    (hi2496 : levels model 2496 0 + 2496*SpinTwo.K ≤ 0) :
    J/6200 < sInf ((fun n => physicalLevels model J n 1 - physicalLevels model J n 0) ''
      {n : ℕ | 4 ≤ n ∧ Even n}) := by
  obtain ⟨space⟩ := space_trace
  apply physical_gap_inf model hJ
  apply SpinTwo.gap_from_four_bounds (by norm_num : (0:ℝ) < 1) physical_order space heat
  · simpa only [div_one] using lo224
  · simpa only [div_one] using lo312
  · simpa only [div_one] using hi2496

/-- Equivalent formulation using the matrix Gibbs trace and a common margin.
For each length there is a single lowest index in the full eigenvalue list.
Every other index is separated from it by more than the same constant c. -/
theorem uniform_full_gap {J : ℝ} (hJ : 0 < J)
    (heat : Real.exp (-8 * (224 * SpinTwo.K)) * model.partitionFunction 224 8 ≤ 67.3)
    (lo224 : -0.00132 ≤ levels model 224 0 + 224*SpinTwo.K)
    (lo312 : -0.000261 ≤ levels model 312 0 + 312*SpinTwo.K)
    (hi2496 : levels model 2496 0 + 2496*SpinTwo.K ≤ 0) :
    ∃ c : ℝ, J/6200 < c ∧ ∀ n : ℕ, 4 ≤ n → Even n →
      ∃ g, ∀ i, i ≠ g → J * model.spectrum n g + c < J * model.spectrum n i := by
  have ht : SpinTwo.shiftedTrace 1 (levels model) 224 8 ≤ 67.3 := by
    rw [shiftedTrace_eq]
    simpa only [Nat.cast_ofNat] using heat
  obtain ⟨c, hc, h'⟩ := exists_between (periodic_gap hJ ht lo224 lo312 hi2496)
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
