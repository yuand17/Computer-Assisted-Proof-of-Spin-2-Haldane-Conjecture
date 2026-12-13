import Haldane.Basic

/-!
# Power sums of a countable probability law

The simple head has probability `x`. The remaining mass is `1 - x`. Three
copies of a largest tail atom imply the individual cap `3 * b i ≤ 1 - x`.
Only this consequence of multiplicity enters the moment comparison.
-/

namespace Haldane.Law

variable (d : Law)

theorem x_le_one : d.x ≤ 1 := by
  linarith [d.triple 0, d.nonneg 0]

theorem summable_pow {s : ℝ} (hs : 1 ≤ s) : Summable (fun i => d.b i ^ s) := by
  exact Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (d.nonneg i) s)
    (fun i => Real.rpow_le_self_of_le_one (d.nonneg i) ((d.head i).trans d.x_le_one) hs)
    d.total.summable

theorem moment_pos {s : ℝ} (hs : 1 ≤ s) : 0 < d.moment s := by
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos d.xpos s)
    ((d.summable_pow hs).hasSum.nonneg fun i => Real.rpow_nonneg (d.nonneg i) s)

theorem moment_le_one {s : ℝ} (hs : 1 ≤ s) : d.moment s ≤ 1 := by
  have ht : (∑' i, d.b i ^ s) ≤ 1 - d.x :=
    hasSum_le
      (fun i => Real.rpow_le_self_of_le_one (d.nonneg i) ((d.head i).trans d.x_le_one) hs)
      (d.summable_pow hs).hasSum d.total
  unfold moment
  linarith [Real.rpow_le_self_of_le_one d.xpos.le d.x_le_one hs]

theorem summable_sq : Summable (fun i => d.b i ^ 2) := by
  simpa only [Real.rpow_two] using d.summable_pow (s := 2) (by norm_num)

theorem moment_two : d.moment 2 = d.x ^ 2 + ∑' i, d.b i ^ 2 := by
  simp only [moment, Real.rpow_two]

private theorem moment_le_tail_bound {y : ℝ} (h : ∀ i, d.b i ≤ y) :
    d.moment 2 ≤ d.x ^ 2 + y * (1 - d.x) := by
  rw [d.moment_two]
  refine add_le_add le_rfl (hasSum_le ?_ d.summable_sq.hasSum (d.total.mul_left y))
  intro i
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h i) (d.nonneg i)

theorem moment_le_head : d.moment 2 ≤ d.x := by
  calc
    d.moment 2 ≤ d.x ^ 2 + d.x * (1 - d.x) := d.moment_le_tail_bound d.head
    _ = d.x := by ring

theorem moment_le_cap {g : ℝ} (h : ∀ i, d.b i ≤ g * d.x) :
    d.moment 2 ≤ d.x ^ 2 + g * d.x * (1 - d.x) :=
  d.moment_le_tail_bound h

theorem moment_le_triple : d.moment 2 ≤ d.x ^ 2 + (1 - d.x) ^ 2 / 3 := by
  calc
    d.moment 2 ≤ d.x ^ 2 + (1 - d.x) / 3 * (1 - d.x) :=
      d.moment_le_tail_bound (fun i => by linarith [d.triple i])
    _ = _ := by ring

theorem P_eq_head {q : ℝ} (hq : 0 ≤ q) :
    P q = (1 / (1 + q)) ^ 2 + (1 - 1 / (1 + q)) ^ 2 / 3 := by
  unfold P
  field_simp
  ring

theorem quarter_lt_P {q : ℝ} (hq : 0 ≤ q) (hu : q < 3) : 1 / 4 < P q := by
  unfold P
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_self_pos.mpr (sub_ne_zero.mpr hu.ne)]

/-- The head lies on the increasing branch of the quadratic purity bound.
This remains valid for an infinite spatial list. -/
theorem head_of_purity {q : ℝ} (hq : 0 ≤ q) (hu : q < 3) (hp : P q ≤ d.moment 2) :
    1 ≤ (1 + q) * d.x := by
  have hx : 1 / 4 < d.x := (quarter_lt_P hq hu).trans_le (hp.trans d.moment_le_head)
  have h0 : 1 / 4 < 1 / (1 + q) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  by_contra! hlt
  have hb := hp.trans d.moment_le_triple
  rw [P_eq_head hq] at hb
  have hsum : 0 < 1 / (1 + q) + d.x - 1 / 2 := by linarith
  nlinarith [mul_pos (sub_pos.mpr hlt) hsum]

end Haldane.Law
