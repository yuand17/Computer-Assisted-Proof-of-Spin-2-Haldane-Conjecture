import Haldane.Cover
import Haldane.Interpolation
import Haldane.Factors
import Haldane.Direct

/-!
# Soundness of finite width transitions

An entry changes only the width. A subsequent link changes the width and
time by the same factor. The two estimates at the new corner use different
orders of these changes. The width-first estimate at the old time also
controls every intervening even length.
-/

namespace Haldane.Cert
open Real

private theorem width_ratio {w W : ℕ} (hw : RingSize w)
    (hlo : w < W) (hhi : W ≤ 2 * w) (heven : W % 2 = 0) :
    RingSize W ∧ 0 < w ∧ 1 ≤ ratio w W ∧ ratio w W ≤ 2 ∧
    (W : ℝ) = ratio w W * (w : ℝ) := by
  have hw4 := hw.1
  refine ⟨⟨by omega, Nat.even_iff.mpr heven⟩, by omega, ?_, ?_, ?_⟩
  · exact (one_le_div hw.pos).mpr (by exact_mod_cast hlo.le)
  · exact (div_le_iff₀ hw.pos).mpr (by exact_mod_cast hhi)
  · exact (div_mul_cancel₀ _ hw.pos.ne').symm

variable {D : Data} (H : Axes D)
include H

/-- At an entry the certified bounds are for the widened rectangle at
unchanged time B. The fixed-size gap covers its entire shorter prefix. -/
theorem entry_sound {B : ℝ} {a b : Point} {c : Cross} {d : Direct}
    (hB : 0 < B) (hw : RingSize a.w) (hp : val a.p ≤ D.T (2 * a.w) B)
    (hs : val a.s ≤ D.S a.w B) (ok : entryOK a b c d = true) :
    Reached D (B / b.w) b := by
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hlo, hhi, heven, hshort⟩, hc⟩, hd⟩ := ok
  obtain ⟨hW, hw0, hj, hj2, he⟩ := width_ratio hw hlo hhi heven
  obtain ⟨vc, bc⟩ := cross_sound hw0 hlo.le val_M.ge hc
  obtain ⟨vd, bd⟩ := direct_sound hw0 hlo.le val_M.ge hd
  have he2 : ((2 * b.w : ℕ) : ℝ) = 2 * ratio a.w b.w * a.w := by
    push_cast
    rw [mul_assoc, ← he]
  refine ⟨?_, ?_⟩
  · rw [AtPoint, div_mul_cancel₀ _ hW.pos.ne']
    exact ⟨hW, bc.trans (H.width_cross hw hW.twice hB hj hj2 he2 (val_nonneg _) hp hs vc),
      bd.trans (H.width_direct hw hW hB hj hj2 he hs vd)⟩
  · intro L hL hlen
    apply lt_of_lt_of_le _ (H.floor hL)
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 6200) hL.pos, one_mul]
    exact_mod_cast (show L < 2 * 6200 by omega)

/-- A checked link advances both purities and the prefix gap guarantee. -/
theorem link_sound {z : ℝ} {cap beta : ℕ} {a b : Point} {c : Link}
    (st : Settings z cap beta) (ok : linkOK cap beta a b c = true)
    (ha : Reached D z a) : Reached D z b := by
  simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hlo, hhi, heven, hpM⟩, hcap⟩, hx⟩, hy⟩, ht⟩, hs'⟩, hcov⟩ := ok
  obtain ⟨⟨hw, hp, hs⟩, hprefix⟩ := ha
  obtain ⟨hW, hw0, hj, hj2, he⟩ := width_ratio hw hlo hhi heven
  have hB := mul_pos st.positive hw.pos
  have htime : ratio a.w b.w * (z * a.w) = z * b.w := by
    rw [← mul_assoc, mul_comm _ z, mul_assoc, ← he]
  -- The two thermal inversions are at the same time but different widths.
  have hcap0 : exp (-(z * a.w) / a.w) ≤ val cap := by
    rw [← neg_mul, mul_div_cancel_right₀ _ hw.pos.ne']
    exact st.thermal
  have hcap1 := next_cap hw0 (hw0.trans hlo) st.thermal hcap
  obtain ⟨vx, bx⟩ := cross_sound hw0 hlo.le val_M.ge hx
  obtain ⟨vy, by'⟩ := cross_sound hw0 hlo.le hcap0 hy
  obtain ⟨vt, bt⟩ := direct_sound hw0 hlo.le hcap1 ht
  obtain ⟨vs, bs⟩ := direct_sound hw0 hlo.le val_M.ge hs'
  have interval (L : ℕ) (hL : RingSize L) (low : 2 * a.w ≤ L) (high : L ≤ 2 * b.w) :
      val c.x ≤ D.T L (z * a.w) :=
    bx.trans (H.interpolate hw hW hL hB hj hj2 he low high (val_nonneg _)
      ((val_mono hpM).trans_eq val_M) hp hs vx)
  refine ⟨?_, ?_⟩
  · have hX := interval (2 * b.w) hW.twice (by omega) le_rfl
    have hY := by'.trans (H.time_cross hw hB hj hj2 (val_nonneg _) hp hs (H.fixed_cap hw hB vy))
    have hT := bt.trans (H.time_direct hW hB hj hj2 hX (H.fixed_cap hW hB vt))
    rw [htime] at hT hY
    exact ⟨hW, hT, bs.trans (H.width_direct hw hW (mul_pos st.positive hW.pos)
      hj hj2 he hY vs)⟩
  · intro L hL hlen
    rcases lt_or_ge L (2 * a.w) with hl | hl
    · exact hprefix L hL hl
    exact cover_sound H st.positive st.cutoff hw hL hlen.le (interval L hL hl hlen.le) hcov

end Haldane.Cert
