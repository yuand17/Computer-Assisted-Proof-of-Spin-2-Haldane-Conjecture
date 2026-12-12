import Haldane.SpinTwo

/-!
# Finite-size recursion for the spin-two periodic gap

The separate theorem in Haldane.Analytic takes a single large rectangle.
Here the finite bootstrap reaches one from four physical bounds.
All arithmetic for that passage is checked by the Lean kernel.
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
end Haldane
