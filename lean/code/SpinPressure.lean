import SpinLong
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option maxRecDepth 6000

/-! ONE_SIGN. Keep the spectral and winding inputs separate from the scalar
certificate. The pressure does not require identifying the leading eigenvalue. -/
namespace SpinTwo.Pressure
open Set
noncomputable section

def f (z : ℝ) := z^28 + (1.911-z)^28
def den : ℝ := 1-0.9868^224*(3+2*0.003/(1-0.003))

theorem signed_form {m₀ m₁ m₂ : ℝ}
    (z : m₀ ≤ 2.06297690) (o : 2.09653454 ≤ m₁) (t : m₂ ≤ 2.13083802) :
    m₂-(1.0182+0.966)*m₁+1.0182*0.966*m₀ < -4/10^7 := by
  linarith

theorem right_half : MonotoneOn f (Icc (1.911/2) 1.911) := by
  have hd (x : ℝ) : HasDerivAt f (28*x^27-28*(1.911-x)^27) x := by
    have H := ((hasDerivAt_id' x).pow 28).add (((hasDerivAt_id' x).const_sub 1.911).pow 28)
    unfold f
    simpa [Pi.add_def, Pi.pow_def, sub_eq_add_neg] using H
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 28*x^27-28*(1.911-x)^27)
    (convex_Icc _ _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt)
  intro x hx
  obtain ⟨a,b⟩ := interior_subset hx
  have h := pow_le_pow_left₀ (show 0 ≤ 1.911-x by linarith)
    (show 1.911-x ≤ x by linarith) 27
  linarith

theorem power_bound {v : ℝ} (lo : 0.966 < v) (hi : v < 1.0182) :
    f (v^8) ≤ f (1.0182^8) := by
  have l := pow_le_pow_left₀ (by norm_num) lo.le 8
  have h := pow_le_pow_left₀ (show 0 ≤ v by linarith) hi.le 8
  have endpoint : (1.0182:ℝ)^8 ∈ Icc (1.911/2) 1.911 := by norm_num
  by_cases r : 1.911/2 ≤ v^8
  · exact right_half ⟨r, h.trans endpoint.2⟩ endpoint h
  · have symm : f (v^8) = f (1.911-v^8) := by
      unfold f
      rw [sub_sub_cancel, add_comm]
    rw [symm]
    apply right_half _ endpoint
    · linarith
    · constructor <;> linarith

set_option maxHeartbeats 1000000 in
theorem budget : 0 < den ∧ f (1.0182^8) < 67.3*den := by
  norm_num [f,den]

/-- Consequence of the spectral alternative, angular bound and winding
estimate. The second assumption applies to every possible scalar witness. -/
theorem warm {m₀ m₁ m₂ F : ℝ} (scalar : ℝ → Prop)
    (z : m₀ ≤ 2.06297690) (o : 2.09653454 ≤ m₁) (t : m₂ ≤ 2.13083802)
    (spectral : (¬ ∃ v, scalar v ∧ 0.966 < v ∧ v < 1.0182) →
      0 ≤ m₂-(1.0182+0.966)*m₁+1.0182*0.966*m₀)
    (winding : ∀ v, scalar v → 0.966 < v → v < 1.0182 → den*F ≤ f (v^8)) :
    F < 67.3 := by
  have ex : ∃ v, scalar v ∧ 0.966 < v ∧ v < 1.0182 := by
    by_contra h
    linarith [spectral h, signed_form z o t]
  obtain ⟨v, hv, l, h⟩ := ex
  apply lt_of_mul_lt_mul_left _ budget.1.le
  rw [mul_comm den (67.3 : ℝ)]
  exact lt_of_le_of_lt (le_trans (winding v hv l h) (power_bound l h)) budget.2
end
end SpinTwo.Pressure
#print axioms SpinTwo.Pressure.signed_form
#print axioms SpinTwo.Pressure.warm
