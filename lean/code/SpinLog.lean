import SpinPrelude
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Real-variable bounds for the tail. All decimals are exact rationals. -/
namespace SpinTwo.Tail
open Real Set
noncomputable section

def R (q : ℝ) := log (3/q)
def V (q : ℝ) := q ^ ((3:ℝ)/4)
def K (q : ℝ) := 1 + 0.65*q*R q
def Phi (q : ℝ) := R q - 1.001 - V q/2

theorem log_small {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 0.1) :
    log (1+q) ≤ q-0.46*q^2 := by
  let f := fun x : ℝ => x - 0.5*x^2 + (1/3)*x^3 - log (1+x)
  let D := fun x : ℝ => 1 - 0.5*(2*x) + (1/3)*(3*x^2) - 1/(1+x)
  have der (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (D x) x := by
    have dx := hasDerivAt_id' x
    have dl := (dx.const_add 1).log (by dsimp; positivity)
    have a := ((dx.sub ((dx.pow 2).const_mul 0.5)).add ((dx.pow 3).const_mul (1/3))).sub dl
    simpa [f, D, Pi.add_def, Pi.sub_def, Pi.pow_def] using a
  have mono : MonotoneOn f (Icc 0 0.1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _)
      (fun x hx => (der x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx).1).hasDerivWithinAt)
    intro x hx
    obtain ⟨l,u⟩ := interior_subset hx
    dsimp [D]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [show 0 ≤ x^3 by positivity]
  have r := mono (by norm_num : (0:ℝ) ∈ Icc 0 0.1) ⟨hq,h⟩ hq
  simp [f] at r
  linarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr h), sq_nonneg q]

theorem log30 : 3.4 < log 30 ∧ log 30 < 3.5 := by
  constructor
  · apply (lt_log_iff_exp_lt (by norm_num)).mpr
    apply (pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num) (by decide : 5 ≠ 0)).mp
    rw [← exp_nat_mul, show (5:ℕ)*(3.4:ℝ) = (17:ℕ)*1 by norm_num, exp_nat_mul]
    exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by decide : 17 ≠ 0)).trans
      (by norm_num)
  · apply (log_lt_iff_lt_exp (by norm_num)).mpr
    apply (pow_lt_pow_iff_left₀ (by norm_num) (exp_pos _).le (by decide : 2 ≠ 0)).mp
    rw [← exp_nat_mul, show (2:ℕ)*(3.5:ℝ) = (7:ℕ)*1 by norm_num, exp_nat_mul]
    exact lt_trans (by norm_num)
      (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : 7 ≠ 0))

/-- The tangent to log at 30 controls the small-q cost uniformly. -/
theorem cost {q : ℝ} (hq : 0 < q) (small : q ≤ 0.1) :
    3.4 < R q ∧ q * R q ≤ 0.35 := by
  have lo : 30 ≤ 3/q := (le_div_iff₀ hq).mpr (by linarith)
  have r0 := log30.1.trans_le (log_le_log (by norm_num) lo)
  have tangent := log_le_sub_one_of_pos (show 0 < 3/q/30 by positivity)
  rw [log_div (by positivity) (by norm_num)] at tangent
  have hh := mul_le_mul_of_nonneg_left tangent hq.le
  have e : q*(3/q/30-1) = 0.1-q := by field_simp; ring
  rw [e] at hh
  exact ⟨r0, by unfold R; nlinarith [mul_le_mul_of_nonneg_left log30.2.le hq.le]⟩

/-- A second tangent bound at 48 avoids numerical optimization. -/
theorem control {q : ℝ} (hq : 0 < q) : q*R q ≤ 2*V q := by
  have b : log 48 < 4 := by
    apply (log_lt_iff_lt_exp (by norm_num)).mpr
    rw [show (4:ℝ) = (4:ℕ)*(1:ℝ) by norm_num, exp_nat_mul]
    exact lt_trans (by norm_num)
      (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : 4 ≠ 0))
  let a := q ^ ((1:ℝ)/4)
  have ha : 0 < a := by unfold a; positivity
  have ap : a^4 = q := by
    unfold a
    rw [← rpow_mul_natCast hq.le]
    norm_num
  have eq : 3/q = 48*(1/(2*a))^4 := by rw [← ap]; field_simp; ring
  have mul : a*V q = q := by
    unfold a V
    rw [← rpow_add hq]
    norm_num
  have ub : R q ≤ 2/a := by
    unfold R
    rw [eq,log_mul (by norm_num) (by positivity),log_pow]
    have t := log_le_sub_one_of_pos (show 0 < 1/(2*a) by positivity)
    norm_num only [Nat.cast_ofNat]
    linarith [show 4*(1/(2*a)) = 2/a by field_simp; ring]
  calc
    _ ≤ q*(2/a) := mul_le_mul_of_nonneg_left ub hq.le
    _ = 2*V q := by field_simp; linarith

end
end SpinTwo.Tail
#print axioms SpinTwo.Tail.log_small
#print axioms SpinTwo.Tail.cost
#print axioms SpinTwo.Tail.control
