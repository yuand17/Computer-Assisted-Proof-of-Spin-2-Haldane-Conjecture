import Haldane.Schedule
import Haldane.Crossing
import Haldane.Factors
import Haldane.Direct

/-!
# Soundness of finite width transitions

An entry changes only the width. A subsequent link changes the width and
time by the same factor. The two estimates at the new corner use different
orders of these changes.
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
unchanged time B. -/
theorem entry_sound {B : ℝ} {a b : Point} {c : Cross} {d : Direct}
    (hB : 0 < B) (hw : RingSize a.w) (hp : val a.p ≤ D.T (2 * a.w) B)
    (hs : val a.s ≤ D.S a.w B) (ok : entryOK a b c d = true) :
    AtPoint D (B / b.w) b := by
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hlo, hhi, heven⟩, hc⟩, hd⟩ := ok
  obtain ⟨hW, hw0, hj, hj2, he⟩ := width_ratio hw hlo hhi heven
  obtain ⟨vc, bc⟩ := cross_sound hw0 hlo.le val_M.ge hc
  obtain ⟨vd, bd⟩ := direct_sound hw0 hlo.le val_M.ge hd
  have he2 : ((2 * b.w : ℕ) : ℝ) = 2 * ratio a.w b.w * a.w := by
    push_cast
    rw [mul_assoc, ← he]
  rw [AtPoint, div_mul_cancel₀ _ hW.pos.ne']
  exact ⟨hW, bc.trans (H.width_cross hw hW.twice hB hj hj2 he2 (val_nonneg _) hp hs vc),
    bd.trans (H.width_direct hw hW hB hj hj2 he hs vd)⟩

/-- A checked link advances both purities. -/
theorem link_sound {z : ℝ} {cap : ℕ} {a b : Point} {c : Link}
    (st : Settings z cap) (ok : linkOK cap a b c = true)
    (ha : AtPoint D z a) : AtPoint D z b := by
  simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hlo, hhi, heven⟩, hcap⟩, hx⟩, hy⟩, ht⟩, hs'⟩ := ok
  obtain ⟨hw, hp, hs⟩ := ha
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
  have he2 : ((2 * b.w : ℕ) : ℝ) = 2 * ratio a.w b.w * a.w := by
    push_cast
    rw [mul_assoc, ← he]
  have hX := bx.trans (H.width_cross hw hW.twice hB hj hj2 he2 (val_nonneg _) hp hs vx)
  have hY := by'.trans (H.time_cross hw hB hj hj2 (val_nonneg _) hp hs (H.fixed_cap hw hB vy))
  have hT := bt.trans (H.time_direct hW hB hj hj2 hX (H.fixed_cap hW hB vt))
  rw [htime] at hT hY
  exact ⟨hW, hT, bs.trans (H.width_direct hw hW (mul_pos st.positive hW.pos)
    hj hj2 he hY vs)⟩

end Haldane.Cert
