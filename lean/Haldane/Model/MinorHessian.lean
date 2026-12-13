import Haldane.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The four-variable quadratic at a single exchange

The determinant is the discriminant of the real Rayleigh quadratic.
The sign proof from upper-half-plane stability is in StableFour.
-/
noncomputable section
namespace Haldane.Model.Minor

def hessian (dI dU dS dT c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, dU, c, dS; dU, 0, dT, c; c, dT, 0, dI; dS, c, dI, 0]

theorem hessian_det (dI dU dS dT c : ℝ) :
    (hessian dI dU dS dT c).det = (dI*dU - dS*dT - c^2)^2 - 4*(dS*dT)*c^2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [hessian, Fin.succAbove, Fin.succ, Fin.castSucc]
  ring

theorem minor_upper_sq {a b c : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : c^2 ≤ b)
    (hh : (a-b-c^2)^2 - 4*b*c^2 ≤ 0) : (b-c^2)^2 ≤ 4*a*b := by
  linarith only [hh, sq_nonneg a, mul_nonneg ha (sub_nonneg.mpr hc)]

end Haldane.Model.Minor
