import Haldane.Model.TimeGate
import Haldane.Model.MinorReal

/-! Identification of the real local heat gate with its complex form. -/
noncomputable section
namespace Haldane.Model
open Matrix NormedSpace
open scoped Kronecker

theorem realZ_cast (i j : Fin 5) : (realZ i j : ℂ) = magneticZ i j := by
  fin_cases i <;> fin_cases j <;> norm_num [realZ, magneticZ]

theorem realRaise_cast (i j : Fin 5) : (realRaise i j : ℂ) = raising i j := by
  fin_cases i <;> fin_cases j <;> norm_num [realRaise, raising]

theorem realRaise_transpose_cast (i j : Fin 5) : (realRaiseᵀ i j : ℂ) = raisingᴴ i j := by
  rw [transpose_apply, conjTranspose_apply, ← realRaise_cast]
  simp

theorem signedExchange_cast :
    signedExchange.map Complex.ofReal =
      magneticZ ⊗ₖ magneticZ - (1/2 : ℂ) • (raising ⊗ₖ raisingᴴ + raisingᴴ ⊗ₖ raising) := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp only [signedExchange, map_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
  push_cast
  rw [realZ_cast, realZ_cast, realRaise_cast, realRaise_transpose_cast,
    realRaise_transpose_cast, realRaise_cast]

theorem timeGateC_eq_exp (τ : ℝ) :
    timeGateC τ = exp ((-(τ : ℂ)) • (magneticZ ⊗ₖ magneticZ -
      (1/2:ℂ) • (raising ⊗ₖ raisingᴴ + raisingᴴ ⊗ₖ raising))) := by
  rw [timeGateC, timeGate, ← Minor.exp_real_map, ← signedExchange_cast]
  congr 1
  ext x y : 1
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul]

end Haldane.Model
