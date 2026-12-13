import Haldane.Model.TimeGate

/-! The flipped exchange uses three tensor squares. Keeping the factors
one half as weights avoids changing the normalization of the ladders. -/
noncomputable section
namespace Haldane.Model.Turned
open Matrix

def letter : Fin 3 → Matrix (Fin 5) (Fin 5) ℝ := ![realZ, realRaise, realRaiseᵀ]

def weight : Fin 3 → ℝ := ![1, 1/2, 1/2]

theorem weight_pos (i : Fin 3) : 0 < weight i := by
  fin_cases i <;> norm_num [weight]

end Haldane.Model.Turned
