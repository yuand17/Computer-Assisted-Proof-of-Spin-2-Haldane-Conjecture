import Haldane.Inverse
import Haldane.Monotone
import Haldane.Tangent

/-!
The two power comparisons in equation (5) of the ordinary-purity argument.
The head and tail of the comparison law have values `x` and `h * x`, with
respective total masses `x` and `v * x`. The parameters `v, h` reproduce
the actual purity. The certified pair `u, g` enters only after taking ratios.
-/
noncomputable section
namespace Haldane

private theorem compressed_moment {v h x : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hmass : 1 - x = v * x) (s : ℝ) :
    x ^ s + (1 - x) * (h * x) ^ (s - 1) = (1 + v * h ^ (s - 1)) * x ^ s := by
  rw [hmass, Real.mul_rpow hh.le hx.le, Real.rpow_sub_one hx.ne']
  field_simp

private theorem exact_ratios (d : Law) {v h j : ℝ}
    (hv : 0 < v) (hh : 0 < h) (hh1 : h ≤ 1) (hx' : 1 / (1 + v) ≤ d.x)
    (hp : d.moment 2 = (1 + v * h) / (1 + v) ^ 2) (hj : 1 ≤ j) (hj2 : j ≤ 2) :
    C v h j ≤ d.moment (2 * j) / d.moment 2 ^ j ∧
    A v h j ≤ d.moment (2 * j) / d.moment j ^ 2 := by
  let x := 1 / (1 + v)
  have hx : 0 < x := by unfold x; positivity
  have hmass : 1 - x = v * x := by unfold x; field_simp; ring
  have hp' : d.moment 2 = (1 + v * h) * x ^ 2 := by
    rw [hp]
    unfold x
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  have hmean : d.moment 2 = x ^ 2 + (1 - x) * (h * x) := by
    rw [hp', hmass]
    ring
  obtain ⟨hl, hr⟩ := moment_compare d hx hx' (mul_pos hh hx)
    (mul_le_of_le_one_left hx.le hh1) hmean hj hj2
  rw [compressed_moment hx hh hmass] at hl hr
  have hpow : d.moment 2 ^ j = (1 + v * h) ^ j * x ^ (2 * j) := by
    rw [hp', Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_two x,
      ← Real.rpow_mul hx.le]
  have hsq : (x ^ j) ^ 2 = x ^ (2 * j) := by
    rw [← Real.rpow_two (x ^ j), ← Real.rpow_mul hx.le, mul_comm j]
  have hjpos := d.moment_pos hj
  have h2pos := d.moment_pos (s := 2) (by norm_num)
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    rw [hpow, ← mul_assoc, C, div_mul_cancel₀ _ (by positivity)]
    exact hl
  · apply (le_div_iff₀ (by positivity)).2
    have hA : 0 ≤ A v h j := by unfold A; positivity
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hjpos.le hr 2) hA).trans ?_
    rw [mul_pow, hsq, ← mul_assoc, A, div_mul_cancel₀ _ (by positivity)]
    exact hl

/-- Simultaneous bounds for crossing one axis and powering the other.
The certified inverse can be rounded upwards in either allowed branch. -/
theorem moment_bounds (d : Law) {u g j : ℝ} (hc : Cap d u g)
    (hj : 1 ≤ j) (hj2 : j ≤ 2) :
    C u g j ≤ d.moment (2 * j) / d.moment 2 ^ j ∧
    A u g j ≤ d.moment (2 * j) / d.moment j ^ 2 := by
  have hg := hc.2.1
  have hg1 := hc.2.2.1
  by_cases hd : d.moment 2 < 1
  · obtain ⟨v, h, hv, hvu, hh, hh1, hpair, hx, hp⟩ := exact_inverse d hc hd
    obtain ⟨hC, hA⟩ := factors_antitone hv hvu hh hh1 hg hg1 hpair hj hj2
    obtain ⟨hC', hA'⟩ := exact_ratios d hv hh hh1 hx hp hj hj2
    exact ⟨hC.trans hC', hA.trans hA'⟩
  · -- Purity one forces the head to carry all the mass.
    have hp := (d.moment_le_one (s := 2) (by norm_num)).antisymm (le_of_not_gt hd)
    have hx : 1 ≤ d.x := hp.ge.trans d.moment_le_head
    obtain ⟨hl, _⟩ := moment_compare d (x := 1) (y := 1) zero_lt_one hx
      zero_lt_one le_rfl (by simpa using hp) hj hj2
    have hm : 1 ≤ d.moment (2 * j) := by simpa using hl
    obtain ⟨hC, hA⟩ := factors_le_one hc.1 hg hg1 hj
    constructor
    · simpa [hp] using hC.trans hm
    · refine hA.trans ((le_div_iff₀ (pow_pos (d.moment_pos hj) 2)).2 ?_)
      rw [one_mul]
      exact (pow_le_one₀ (d.moment_pos hj).le (d.moment_le_one hj)).trans hm

end Haldane
