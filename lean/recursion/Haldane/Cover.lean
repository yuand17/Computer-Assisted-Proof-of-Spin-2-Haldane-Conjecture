import Haldane.Schedule
import Haldane.Roots
import Haldane.Direct

/-!
# Length coverage between consecutive schedule points

The thermal crossing lower bound is available throughout the interval.
For a short interval the fixed-ring gap suffices. Otherwise the certificate
tests a strict purity inequality at an upper bound for the required purity.
No spatial list at the half length of the ring being tested is used.
-/

namespace Haldane.Cert

open Real Filter Topology

/- Strictness follows by moving the inverse parameter a little to the left.
   This permits the same gap inversion as in the infinite continuation. -/
private theorem strict_gap {D : Data} (H : Axes D) {L : ℕ} {B q : ℝ}
    (hL : RingSize L) (hB : 0 < B) (hq : 0 < q) (hq3 : q < 3)
    (hp : P q < D.T L B) : log (3 / q) < B * D.gap L := by
  have hc : ContinuousAt P q := by unfold P; fun_prop (disch := positivity)
  have ht : ∀ᶠ t in 𝓝 q, P t < D.T L B := hc.eventually (gt_mem_nhds hp)
  have hpos : ∀ᶠ t in 𝓝 q, 0 < t := lt_mem_nhds hq
  obtain ⟨u, huq, hu, hpu⟩ := (hpos.and ht).exists_lt
  refine lt_of_lt_of_le ?_ (H.gap_of_purity hL hB hu (huq.trans hq3) hpu.le)
  exact log_lt_log (by positivity) (div_lt_div_of_pos_left (by norm_num) hu huq)

private theorem cutoff_purity {r x : ℕ}
    (hc : M * (M ^ 2 + 3 * r ^ 2) < x * (M + 3 * r) ^ 2) :
    P (3 * val r) < val x := by
  have h : (M : ℝ) * ((M : ℝ) ^ 2 + 3 * (r : ℝ) ^ 2) <
      (x : ℝ) * ((M : ℝ) + 3 * (r : ℝ)) ^ 2 := by exact_mod_cast hc
  have hM := M_pos
  unfold P val
  field_simp
  linarith only [h]

private theorem cutoff_log {z : ℝ} {w beta r : ℕ} (hb : val beta ≤ exp (-z / 6200))
    (hr : 0 < val r) (h : lower w 1 beta r = true) :
    z * w * (1 / 6200) ≤ log (3 / (3 * val r)) := by
  have hp := lower_sound (by norm_num) h
  rw [ratio, Nat.cast_one, div_one, rpow_natCast] at hp
  have he := hp.trans (pow_le_pow_left₀ (val_nonneg beta) hb w)
  rw [← exp_nat_mul] at he
  have hl := log_le_log hr he
  rw [log_exp] at hl
  rw [show (3 : ℝ) / (3 * val r) = (val r)⁻¹ by field_simp, log_inv]
  linarith only [hl]

/-- A single integer test covers any ring up to twice the new width for
which the stated thermal lower bound holds at the old time. -/
theorem cover_sound {D : Data} (H : Axes D) {w W x beta r L : ℕ} {z : ℝ}
    (hz : 0 < z) (hb : val beta ≤ exp (-z / 6200)) (hw : RingSize w)
    (hL : RingSize L) (hle : L ≤ 2 * W) (hX : val x ≤ D.T L (z * w))
    (h : coverOK w W x beta r = true) : 1 / 6200 < D.gap L := by
  simp only [coverOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hW | ⟨⟨hr, hrM, hc⟩, hp⟩
  · refine lt_of_lt_of_le ?_ (H.floor hL)
    rw [div_lt_div_iff₀ (by norm_num) hL.pos]
    have hlt : (L : ℝ) < 2 * 6200 := by exact_mod_cast (by omega : L < 2 * 6200)
    linarith only [hlt]
  · have hv := val_pos hr
    have hv1 : val r < 1 := (div_lt_iff₀ M_pos).mpr (by simpa using
      (show (r : ℝ) < M by exact_mod_cast hrM))
    have hB := mul_pos hz hw.pos
    have hg := strict_gap H hL hB (by positivity : 0 < 3 * val r)
      (by linarith only [hv1]) ((cutoff_purity hc).trans_le hX)
    exact (mul_lt_mul_iff_right₀ hB).mp ((cutoff_log hb hv hp).trans_lt hg)

end Haldane.Cert
