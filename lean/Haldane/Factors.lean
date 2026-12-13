import Haldane.Roots

/-!
Soundness of the integer inequalities for a single crossing or a direct
power comparison. A lower numerator and an upper denominator are sufficient.
The exponents below use the actual ratio of the two integer widths.
-/
namespace Haldane.Cert

private theorem ratio_twice_sub {w W : ℕ} (hw : 0 < w) (hW : w ≤ W) :
    ratio w (2 * W - w) = 2 * ratio w W - 1 := by
  unfold ratio
  rw [Nat.cast_sub (by omega : w ≤ 2 * W)]
  push_cast
  field_simp

private theorem ratio_sub {w W : ℕ} (hw : 0 < w) (hW : w ≤ W) :
    ratio w (W - w) = ratio w W - 1 := by
  unfold ratio
  rw [Nat.cast_sub hW, sub_div, div_self (by positivity)]

private theorem scale_base {u g d : ℕ} (h : M ^ 2 + u * g ≤ d * M) :
    1 + val u * val g ≤ val d := by
  have hm := M_pos
  have hr : (M : ℝ) ^ 2 + (u : ℝ) * g ≤ (d : ℝ) * M := by exact_mod_cast h
  unfold val
  field_simp
  linarith only [hr]

private theorem scale_cross {X b k u a : ℕ} (hb : 0 < b)
    (h : X * b * M ≤ k * (M ^ 2 + u * a)) :
    val X ≤ val k * ((1 + val u * val a) / val b) := by
  have hm := M_pos
  have hr : (X : ℝ) * b * M ≤ (k : ℝ) * ((M : ℝ) ^ 2 + (u : ℝ) * a) := by
    exact_mod_cast h
  rw [← mul_div_assoc, le_div_iff₀ (val_pos hb)]
  unfold val
  field_simp
  linarith only [hr]

private theorem scale_direct {X b u a : ℕ}
    (h : X * (M ^ 2 + u * b) ^ 2 ≤ M ^ 3 * (M ^ 2 + u * a)) :
    val X ≤ (1 + val u * val a) / (1 + val u * val b) ^ 2 := by
  have hm := M_pos
  have hr : (X : ℝ) * ((M : ℝ) ^ 2 + (u : ℝ) * b) ^ 2 ≤
      (M : ℝ) ^ 3 * ((M : ℝ) ^ 2 + (u : ℝ) * a) := by exact_mod_cast h
  unfold val
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith only [hr]

/-- A crossing certifies the inverse for the secondary purity and the
new lower bound for the primary purity. -/
theorem cross_sound {w W p s cap X : ℕ} {c : Cross} {t : ℝ} (hw : 0 < w)
    (hW : w ≤ W) (ht : t ≤ val cap) (h : crossOK w W p s cap X c = true) :
    Valid (val s) t (val c.u) (val c.g) ∧
    val X ≤ val p ^ ratio w W * C (val c.u) (val c.g) (ratio w W) := by
  simp only [crossOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hi, ha⟩, hk⟩, hd, hb, hX⟩, hpow⟩ := h
  have hvalid := inv_sound ht hi
  have hu := hvalid.1
  have hg := hvalid.2.1
  have ha' := lower_sound hw ha
  rw [ratio_twice_sub hw hW] at ha'
  have hd' := Real.rpow_le_rpow (by positivity) (scale_base hd)
    (show 0 ≤ ratio w W by unfold ratio; positivity)
  have hb' := hd'.trans (upper_sound hw hpow)
  have ha0 := val_nonneg c.a
  have hb0 := val_pos hb
  refine ⟨hvalid, (scale_cross hb hX).trans ?_⟩
  unfold C
  refine mul_le_mul (lower_sound hw hk) (div_le_div₀ (by positivity) ?_ (by positivity) hb')
    (by positivity) (Real.rpow_nonneg (val_nonneg p) _)
  exact add_le_add_right (mul_le_mul_of_nonneg_left ha' hu.le) _

/-- For the direct comparison the denominator is the square of a sum.
It is increasing in the supplied upper bound on the powered ratio. -/
theorem direct_sound {w W p cap X : ℕ} {c : Direct} {t : ℝ} (hw : 0 < w)
    (hW : w ≤ W) (ht : t ≤ val cap) (h : directOK w W p cap X c = true) :
    Valid (val p) t (val c.u) (val c.g) ∧
    val X ≤ A (val c.u) (val c.g) (ratio w W) := by
  simp only [directOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, ha⟩, hb⟩, hX⟩ := h
  have hvalid := inv_sound ht hi
  have hu := hvalid.1
  have hg := hvalid.2.1
  have ha' := lower_sound hw ha
  have hb' := upper_sound hw hb
  rw [ratio_twice_sub hw hW] at ha'
  rw [ratio_sub hw hW] at hb'
  refine ⟨hvalid, (scale_direct hX).trans ?_⟩
  unfold A
  refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
  · exact add_le_add_right (mul_le_mul_of_nonneg_left ha' hu.le) _
  · exact add_le_add_right (mul_le_mul_of_nonneg_left hb' hu.le) _

end Haldane.Cert
