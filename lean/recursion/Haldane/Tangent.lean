import Haldane.Law

/-!
# Comparing power sums at fixed purity

Weight each atom by its own mass. In this new distribution the mean is exactly
the original second moment. A supporting line at the smaller comparison point
`y` bounds every tail term. The excess above that line at the actual head is
at least the excess at the other comparison point `x`, even after weighting.
The signed formulation handles convex and concave powers in one calculation.
-/

namespace Haldane

private theorem supporting_line {k c : ℝ}
    (hb : ∀ t : ℝ, -1 ≤ t → c * (1 + k * t) ≤ c * (1 + t) ^ k)
    {z t : ℝ} (hz : 0 < z) (ht : 0 ≤ t) :
    c * z ^ k + c * k * z ^ (k - 1) * (t - z) ≤ c * t ^ k := by
  have hs : -1 ≤ t / z - 1 := by linarith [div_nonneg ht hz.le]
  have h := mul_le_mul_of_nonneg_right (hb _ hs) (Real.rpow_nonneg hz.le k)
  rw [show 1 + (t / z - 1) = t / z by ring, Real.div_rpow ht hz.le,
    mul_assoc c (t ^ k / z ^ k), div_mul_cancel₀ _ (Real.rpow_pos_of_pos hz k).ne'] at h
  rw [Real.rpow_sub_one hz.ne']
  convert h using 1
  field_simp

private theorem signed_moment_compare (d : Law) {x y s c : ℝ}
    (hx : 0 < x) (hx' : x ≤ d.x) (hy : 0 < y) (hy' : y ≤ x)
    (hp : d.moment 2 = x ^ 2 + (1 - x) * y) (hs : 1 ≤ s)
    (hb : ∀ t : ℝ, -1 ≤ t → c * (1 + (s - 1) * t) ≤ c * (1 + t) ^ (s - 1)) :
    c * (x ^ s + (1 - x) * y ^ (s - 1)) ≤ c * d.moment s := by
  let k := s - 1
  let slope := fun z : ℝ => c * k * z ^ (k - 1)
  let a := slope y
  let b := c * y ^ k - a * y
  have hpow (t : ℝ) (ht : 0 ≤ t) : t ^ s = t ^ k * t := by
    have hk : k + 1 = s := sub_add_cancel _ _
    have h := Real.rpow_add_one' ht (y := k) (by linarith)
    rw [hk] at h
    exact h
  have hline (z t : ℝ) (hz : 0 < z) (ht : 0 ≤ t) :
      c * z ^ k + slope z * (t - z) ≤ c * t ^ k := supporting_line hb hz ht
  have hbase (t : ℝ) (ht : 0 ≤ t) : a * t + b ≤ c * t ^ k := by
    dsimp only [b, a]
    linarith only [hline y t hy ht]
  -- Supporting lines at x and y have ordered slopes.
  have hslope : a ≤ slope x := by
    rcases hy'.eq_or_lt with h | h
    · exact le_of_eq (congrArg slope h)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
    dsimp only [a]
    linarith only [hline y x hy hx.le, hline x y hx hy.le]
  have hhead :
      x * (c * x ^ k - (a * x + b)) ≤ d.x * (c * d.x ^ k - (a * d.x + b)) := by
    have ha := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hx')
    have he : c * x ^ k - (a * x + b) ≤ c * d.x ^ k - (a * d.x + b) := by
      linarith only [ha, hline x d.x hx d.xpos.le]
    exact mul_le_mul hx' he (sub_nonneg.mpr (hbase x hx.le)) d.xpos.le
  -- Sum the supporting line over all non-head atoms, including zero padding.
  have htail :
      a * (d.moment 2 - d.x ^ 2) + b * (1 - d.x) ≤ c * (∑' i, d.b i ^ s) := by
    rw [d.moment_two, add_sub_cancel_left]
    refine hasSum_le ?_ ((d.summable_sq.hasSum.mul_left a).add (d.total.mul_left b))
      ((d.summable_pow hs).hasSum.mul_left c)
    intro i
    dsimp only
    rw [hpow _ (d.nonneg i)]
    linarith only [mul_le_mul_of_nonneg_right (hbase _ (d.nonneg i)) (d.nonneg i)]
  calc
    c * (x ^ s + (1 - x) * y ^ (s - 1)) =
        x * (c * x ^ k - (a * x + b)) + a * d.moment 2 + b := by
      rw [hp, hpow _ hx.le]
      dsimp only [b, k]
      ring
    _ ≤ d.x * (c * d.x ^ k - (a * d.x + b)) + a * d.moment 2 + b :=
      add_le_add_left (add_le_add_left hhead _) _
    _ = c * d.x ^ s + (a * (d.moment 2 - d.x ^ 2) + b * (1 - d.x)) := by
      rw [hpow _ d.xpos.le]
      ring
    _ ≤ c * d.moment s := by
      conv_rhs => rw [Law.moment, mul_add]
      exact add_le_add_right htail _

/-- Compare the two power sums for a countable law to those of a two-point
size-biased distribution with the same mean. The endpoints `j = 1, 2` are included. -/
theorem moment_compare (d : Law) {x y j : ℝ} (hx : 0 < x) (hx' : x ≤ d.x)
    (hy : 0 < y) (hy' : y ≤ x) (hp : d.moment 2 = x ^ 2 + (1 - x) * y)
    (hj : 1 ≤ j) (hj' : j ≤ 2) :
    x ^ (2 * j) + (1 - x) * y ^ (2 * j - 1) ≤ d.moment (2 * j) ∧
    d.moment j ≤ x ^ j + (1 - x) * y ^ (j - 1) := by
  constructor
  · have h := signed_moment_compare d (c := 1) (s := 2 * j) hx hx' hy hy' hp (by linarith)
    simp only [one_mul] at h
    exact h fun _ ht => one_add_mul_self_le_rpow_one_add ht (by linarith)
  · have h := signed_moment_compare d (c := -1) hx hx' hy hy' hp hj
    simp only [neg_one_mul, neg_le_neg_iff] at h
    exact h fun _ ht => rpow_one_add_le_one_add_mul_self ht (by linarith) (by linarith)

end Haldane
