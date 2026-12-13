import Haldane.Model.TurnedBase

/-! Flipping the second magnetic label exchanges the ladder operators
and negates the longitudinal spin. The signed heat generator therefore
becomes a sum of tensor squares. -/
noncomputable section
open Matrix NormedSpace
open scoped Kronecker

namespace Haldane.Model.Turned

def gramGen : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ :=
  ∑ i, weight i • (letter i ⊗ₖ letter i)

theorem realZ_flip (i j : Fin 5) : realZ i.rev j.rev = -realZ i j := by
  fin_cases i <;> fin_cases j <;> norm_num [realZ, magneticZ, Fin.rev]

theorem realRaise_flip (i j : Fin 5) : realRaise i.rev j.rev = realRaise j i := by
  fin_cases i <;> fin_cases j <;> norm_num [realRaise, raising, Fin.rev]

private def flipRight : Equiv.Perm (Fin 5 × Fin 5) :=
  Equiv.prodCongr (Equiv.refl _) Fin.revPerm

private theorem signed_reindex (t : ℝ) :
    (-t) • signedExchange = reindexAlgEquiv ℝ ℝ flipRight (t • gramGen) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change ((-t) • signedExchange) (a,b) (c,d) = (t • gramGen) (a,b.rev) (c,d.rev)
  simp [gramGen, Fin.sum_univ_three, weight, letter, signedExchange, realZ_flip, realRaise_flip]
  ring

open scoped Matrix.Norms.Operator in
theorem flipped (t : ℝ) (a b c d : Fin 5) :
    timeGate t (a,b) (c,d) = exp (t • gramGen) (a,b.rev) (c,d.rev) := by
  let F := reindexAlgEquiv ℝ ℝ flipRight
  have hc : Continuous F := F.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [timeGate, signed_reindex]
  exact congrArg (fun X : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ => X (a,b) (c,d))
    (NormedSpace.map_exp F hc (t • gramGen)).symm

end Haldane.Model.Turned
