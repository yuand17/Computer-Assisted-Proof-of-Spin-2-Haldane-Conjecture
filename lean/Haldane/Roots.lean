import Haldane.IntegerTests

/-!
# Soundness of the integer root and inverse comparisons

All integer endpoints represent multiples of `1 / M`. Raising a nonnegative
real to the positive integer denominator of a rational exponent reduces
each root comparison to a product comparison in the natural numbers.
-/

namespace Haldane.Cert

theorem M_pos : 0 < (M : ℝ) := by norm_num [M]

theorem val_nonneg (a : ℕ) : 0 ≤ val a :=
  div_nonneg (Nat.cast_nonneg _) M_pos.le

theorem val_pos {a : ℕ} (h : 0 < a) : 0 < val a :=
  div_pos (by exact_mod_cast h) M_pos

theorem val_M : val M = 1 := div_self M_pos.ne'

theorem val_mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) M_pos.le

private theorem ratio_pow {a b x : ℕ} (hb : 0 < b) :
    (val x ^ ratio b a) ^ b = val x ^ a := by
  rw [← Real.rpow_mul_natCast (val_nonneg x), ratio,
    div_mul_cancel₀ _ (by exact_mod_cast hb.ne'), Real.rpow_natCast]

private theorem reduce_ratio {a b : ℕ} (hb : 0 < b) :
    0 < b / a.gcd b ∧ ratio b a = ratio (b / a.gcd b) (a / a.gcd b) := by
  have ha' := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb' := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hp : 0 < b / a.gcd b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hb'
    omega
  refine ⟨hp, ?_⟩
  rw [ratio, ratio, div_eq_div_iff (by positivity) (by positivity)]
  norm_cast
  calc
    a * (b / a.gcd b) = (a / a.gcd b * a.gcd b) * (b / a.gcd b) := by rw [ha']
    _ = (a / a.gcd b) * (b / a.gcd b * a.gcd b) := by ring
    _ = (a / a.gcd b) * b := by rw [hb']

theorem lower_sound {a b x y : ℕ} (hb : 0 < b) (h : lower a b x y = true) :
    val y ≤ val x ^ ratio b a := by
  obtain ⟨hd, he⟩ := reduce_ratio (a := a) hb
  rw [he]
  unfold lower at h
  apply le_of_pow_le_pow_left₀ hd.ne' (Real.rpow_nonneg (val_nonneg x) _)
  rw [ratio_pow hd]
  unfold val
  rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos M_pos _) (pow_pos M_pos _)]
  exact_mod_cast of_decide_eq_true h

theorem upper_sound {a b x y : ℕ} (hb : 0 < b) (h : upper a b x y = true) :
    val x ^ ratio b a ≤ val y := by
  obtain ⟨hd, he⟩ := reduce_ratio (a := a) hb
  rw [he]
  unfold upper at h
  apply le_of_pow_le_pow_left₀ hd.ne' (val_nonneg y)
  rw [ratio_pow hd]
  unfold val
  rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos M_pos _) (pow_pos M_pos _)]
  exact_mod_cast of_decide_eq_true h

/-- The cap supplied by the real-valued law can be below the rounded cap.
The integer test uses the same rounded ratio in its purity inequality. -/
theorem inv_sound {p cap u g : ℕ} {t : ℝ} (ht : t ≤ val cap)
    (h : invOK p cap u g = true) : Valid (val p) t (val u) (val g) := by
  unfold invOK at h
  obtain ⟨hu, hg, hgM, hc, he⟩ := of_decide_eq_true h
  refine ⟨val_pos hu, val_pos hg, (val_mono hgM).trans_eq val_M, ?_, ?_⟩
  · rcases hc with ⟨heq, hu3⟩ | hcap
    · left
      constructor
      · rw [heq]
        unfold val
        push_cast
        ring
      · exact (div_lt_iff₀ M_pos).2 (by exact_mod_cast hu3)
    · exact Or.inr (ht.trans (val_mono hcap))
  · have hc : (M : ℝ) * ((M : ℝ)^2 + (u : ℝ) * g) ≤ (p : ℝ) * ((M : ℝ) + u)^2 := by
      exact_mod_cast he
    unfold val
    have hM := M_pos
    field_simp
    linarith only [hc]

/-- At the enlarged width the old inverse temperature is still in use.
The thermal ratio bound is the old one raised to the power `w / W`. -/
theorem next_cap {z : ℝ} {w W cap c : ℕ} (hw : 0 < w) (hW : 0 < W)
    (hc : Real.exp (-z) ≤ val cap) (hu : upper w W cap c = true) :
    Real.exp (-(z * w) / W) ≤ val c := by
  have hr : 0 < ratio W w := by unfold ratio; positivity
  rw [show -(z * w) / W = -z * ratio W w by unfold ratio; ring, Real.exp_mul]
  exact (Real.rpow_le_rpow (Real.exp_pos _).le hc hr.le).trans (upper_sound hW hu)

end Haldane.Cert
