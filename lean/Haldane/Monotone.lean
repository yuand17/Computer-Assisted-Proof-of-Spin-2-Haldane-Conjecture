import Haldane.Basic

/-!
The two moment bounds decrease along either choice of the inverse.
For a fixed tail cap it suffices to compare two linear growth factors.
For the multiplicity cap the factors are power sums of a four-point law.
-/
noncomputable section
namespace Haldane

private theorem linear_factor_antitone {v u a b c : ℝ}
    (hv : 0 ≤ v) (hvu : v ≤ u) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) :
    (1 + u * a) / (1 + u * b) ^ c ≤ (1 + v * a) / (1 + v * b) ^ c := by
  have hu := hv.trans hvu
  have hb := ha.trans hab
  have hratio : (1 + u * a) / (1 + v * a) ≤ (1 + u * b) / (1 + v * b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr hab)]
  have hone : 1 ≤ (1 + u * b) / (1 + v * b) := by
    rw [one_le_div (by positivity)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hvu hb) _
  have h := hratio.trans (Real.self_le_rpow_of_one_le hone hc)
  rw [Real.div_rpow (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (1 + v * a)]
  exact h

private theorem fixed_factors {v u g j : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u)
    (hg : 0 < g) (hg1 : g ≤ 1) (hj : 1 ≤ j) :
    C u g j ≤ C v g j ∧ A u g j ≤ A v g j := by
  have ha := Real.rpow_nonneg hg.le (2 * j - 1)
  have hab : g ^ (2 * j - 1) ≤ g := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hg hg1
      (show (1 : ℝ) ≤ 2 * j - 1 by linarith)
  have hac : g ^ (2 * j - 1) ≤ g ^ (j - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
  refine ⟨linear_factor_antitone hv hvu ha hab hj, ?_⟩
  simpa only [A, Real.rpow_two] using
    linear_factor_antitone hv hvu ha hac (show (1 : ℝ) ≤ 2 by norm_num)

/-- Moving the two endpoints inward at fixed total mass decreases a convex
power sum. The three equal tail entries move one third as far as the head. -/
private theorem four_atom_compare {a b d e p : ℝ} (hb : 0 ≤ b) (hbd : b < d)
    (hde : d ≤ e) (hea : e < a) (hmass : a - e = 3 * (d - b)) (hp : 1 ≤ p) :
    e ^ p + 3 * d ^ p ≤ a ^ p + 3 * b ^ p := by
  have ha : 0 ≤ a := by linarith
  have hf := convexOn_rpow hp
  have h := (hf.secant_mono_aux2 hb ha hbd (hde.trans_lt hea)).trans
    (hf.secant_mono_aux3 hb ha (hbd.trans_le hde) hea)
  rw [div_le_div_iff₀ (sub_pos.mpr hbd) (sub_pos.mpr hea), hmass,
      ← mul_assoc, mul_le_mul_iff_left₀ (sub_pos.mpr hbd)] at h
  linarith only [h]

private def fourPower (x c : ℝ) : ℝ := (1 + 3 * x ^ c) / (1 + 3 * x) ^ c

private theorem fourPower_eq {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    fourPower x c = (1 / (1 + 3 * x)) ^ c + 3 * (x / (1 + 3 * x)) ^ c := by
  rw [fourPower, Real.div_rpow zero_le_one (by positivity),
    Real.div_rpow hx (by positivity), Real.one_rpow, add_div, mul_div_assoc]

private theorem fourPower_antitone {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) (hc : 1 ≤ c) : fourPower y c ≤ fourPower x c := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hy0 := hx.trans hlt.le
  rw [fourPower_eq hx, fourPower_eq hy0]
  apply four_atom_compare (by positivity) _ _ _ _ hc
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · exact div_le_div_of_nonneg_right hy (by positivity)
  · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · field_simp
    ring

private theorem triple_C {u g : ℝ} (hg : 0 < g) (hu : g = u / 3) (j : ℝ) :
    C u g j = fourPower (g ^ 2) j := by
  rw [C, fourPower, show u = 3 * g by linarith, Real.rpow_sub_one hg.ne',
    Real.rpow_mul hg.le, Real.rpow_two]
  have h : 3 * g * ((g ^ 2) ^ j / g) = 3 * (g ^ 2) ^ j := by field_simp
  rw [h, show 3 * g * g = 3 * g ^ 2 by ring]

private theorem triple_A {u g : ℝ} (hg : 0 < g) (hu : g = u / 3) (j : ℝ) :
    A u g j = fourPower (g ^ j) 2 := by
  rw [A, fourPower, show u = 3 * g by linarith, Real.rpow_sub_one hg.ne',
    Real.rpow_sub_one hg.ne', mul_comm (2 : ℝ) j, Real.rpow_mul hg.le,
    Real.rpow_two (1 + 3 * g ^ j)]
  rw [show 3 * g * ((g ^ j) ^ (2 : ℝ) / g) = 3 * (g ^ j) ^ (2 : ℝ) by field_simp,
      show 3 * g * (g ^ j / g) = 3 * g ^ j by field_simp]

/-- An upper bound on the inverse parameter suffices for both moment tests.
The upper endpoint of the interpolation range is included for compatibility
with the moment lemma. Monotonicity itself holds for all `j ≥ 1`. -/
theorem factors_antitone {v h u g j : ℝ} (hv : 0 < v) (hvu : v ≤ u) (hh : 0 < h)
    (hh1 : h ≤ 1) (hg : 0 < g) (hg1 : g ≤ 1)
    (hpair : h = g ∨ (h = v / 3 ∧ g = u / 3)) (hj : 1 ≤ j) (_hj2 : j ≤ 2) :
    C u g j ≤ C v h j ∧ A u g j ≤ A v h j := by
  rcases hpair with rfl | ⟨hhv, hgu⟩
  · exact fixed_factors hv.le hvu hh hh1 hj
  have hhg : h ≤ g := by linarith
  have hj0 : 0 ≤ j := by linarith
  rw [triple_C hg hgu, triple_C hh hhv, triple_A hg hgu, triple_A hh hhv]
  exact ⟨fourPower_antitone (sq_nonneg h) (pow_le_pow_left₀ hh.le hhg 2)
           (pow_le_one₀ hg.le hg1) hj,
         fourPower_antitone (Real.rpow_nonneg hh.le j) (Real.rpow_le_rpow hh.le hhg hj0)
           (Real.rpow_le_one hg.le hg1 hj0) (by norm_num)⟩

theorem factors_le_one {u g j : ℝ} (hu : 0 < u) (hg : 0 < g) (hg1 : g ≤ 1)
    (hj : 1 ≤ j) : C u g j ≤ 1 ∧ A u g j ≤ 1 := by
  simpa [C, A] using fixed_factors le_rfl hu.le hg hg1 hj

/-- A crossing at the right endpoint also controls all intermediate widths. -/
theorem C_antitone_exponent {u g j J : ℝ} (hu : 0 < u) (hg : 0 < g)
    (hg1 : g ≤ 1) (hle : j ≤ J) : C u g J ≤ C u g j := by
  unfold C
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)) hu.le) _
  · exact Real.rpow_le_rpow_of_exponent_le (by simpa using (mul_nonneg hu.le hg.le)) hle

/-- The two equal lower purities and a multiplicity inverse give the
one-direction crossing used at the start of a small step. -/
theorem m_eq {q j : ℝ} (hq : 0 < q) : (P q) ^ j * C q (q / 3) j = m q j := by
  have hq3 : 0 < q / 3 := by positivity
  rw [triple_C hq3 rfl, fourPower, P, m,
    show q ^ 2 / 3 = 3 * (q / 3) ^ 2 by ring,
    Real.div_rpow (by positivity) (by positivity),
    Real.rpow_mul hq3.le, Real.rpow_mul (show 0 ≤ 1 + q by positivity),
    Real.rpow_two, Real.rpow_two]
  field_simp

/-- After the second direction the new inverse is the powered tail ratio. -/
theorem A_eq {q j : ℝ} (hq : 0 < q) : A q (q / 3) j = P (3 * (q / 3) ^ j) := by
  have hq3 : 0 < q / 3 := by positivity
  rw [triple_A hq3 rfl, fourPower, P, Real.rpow_two, Real.rpow_two]
  ring

end Haldane
