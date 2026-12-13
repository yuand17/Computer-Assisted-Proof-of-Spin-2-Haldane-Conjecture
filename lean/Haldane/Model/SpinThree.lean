import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases

/-! Three distinct magnetizations at a fixed energy imply multiplicity at least three. -/
namespace Haldane.Model
open Matrix WithLp

/-- Only the three joint eigenvector identities are needed. The argument
allows additional degeneracies at the same energy. -/
theorem three_finrank {ι : Type} [Fintype ι] [DecidableEq ι] (H Z : Matrix ι ι ℂ)
    {e : ℂ} (u v w : ι → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h₁ : H *ᵥ u = e • u) (h₂ : H *ᵥ v = e • v) (h₃ : H *ᵥ w = e • w)
    (hzu : Z *ᵥ u = u) (hzv : Z *ᵥ v = 0) (hzw : Z *ᵥ w = -w) :
    3 ≤ Module.finrank ℂ (Module.End.eigenspace H.toEuclideanLin e) := by
  let V := Module.End.eigenspace H.toEuclideanLin e
  let x : Fin 3 → (ι → ℂ) := ![u, v, w]
  let m : Fin 3 → ℂ := ![1, 0, -1]
  have hm : Function.Injective m := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [m]
  have hx (i : Fin 3) : toLp 2 (x i) ∈ V := by
    have h : H *ᵥ x i = e • x i := by
      fin_cases i <;> simp [x, h₁, h₂, h₃]
    exact Module.End.mem_eigenspace_iff.mpr (congrArg (toLp 2) h)
  let f : Fin 3 → V := fun i ↦ ⟨toLp 2 (x i), hx i⟩
  have hf : LinearIndependent ℂ f := by
    apply LinearIndependent.of_comp V.subtype
    apply Module.End.eigenvectors_linearIndependent' Z.toEuclideanLin m hm
    intro i
    change Module.End.HasEigenvector Z.toEuclideanLin (m i) (toLp 2 (x i))
    have h : Z *ᵥ x i = m i • x i := by
      fin_cases i <;> simp [x, m, hzu, hzv, hzw]
    refine ⟨Module.End.mem_eigenspace_iff.mpr (congrArg (toLp 2) h), ?_⟩
    fin_cases i <;> simp [x, hu, hv, hw]
  simpa using hf.fintype_card_le_finrank

end Haldane.Model
