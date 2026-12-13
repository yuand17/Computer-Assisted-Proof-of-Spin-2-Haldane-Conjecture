import Haldane.Interpolation
import Haldane.Direct
import Haldane.Slope
import Haldane.Potential

/-!
# Continuation to every larger even length

One move from `w` to `w + 2` costs a small amount in the intermediate
purity. The potential compensates for this loss when time is increased.
The proof for a requested length uses only finitely many such moves.
-/
noncomputable section
namespace Haldane

/-- Everything needed at one rectangle. No gap bound at a subsequent
length is part of this predicate. -/
structure Ready (D : Data) (w : ℕ) (B q : ℝ) : Prop where
  size : RingSize w
  large : 2000 ≤ w
  time : 0 < B
  positive : 0 < q
  small : q ≤ 0.1
  thermal : P q ≤ D.T (2*w) B
  spatial : P q ≤ D.S w B

namespace Ready
variable {D : Data} {w L : ℕ} {B q : ℝ}

private theorem width_step (h : Ready D w B q) :
    RingSize (w+2) ∧ ∃ j : ℝ, 1 ≤ j ∧ j ≤ 1.001 ∧
      ((w+2 : ℕ) : ℝ) = j * (w : ℝ) := by
  have hp := h.size.pos
  have hmin : (2000 : ℝ) ≤ w := by exact_mod_cast h.large
  refine ⟨⟨by have := h.large; omega, h.size.2.add even_two⟩,
    ((w:ℝ) + 2) / w, (one_le_div hp).mpr (by linarith),
    (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  push_cast
  exact (div_mul_cancel₀ _ hp.ne').symm

/-- A single step both covers the full intervening interval and yields
another admissible rectangle whose potential per unit time is no smaller. -/
theorem advance (H : Scaling D) (h : Ready D w B q) :
    (∀ L : ℕ, RingSize L → 2*w ≤ L → L ≤ 2*(w+2) → Phi q / B < D.gap L) ∧
    ∃ B' q' : ℝ, Ready D (w+2) B' q' ∧ Phi q / B ≤ Phi q' / B' := by
  obtain ⟨hW, j, hj, hJ, he⟩ := width_step h
  have hj0 : 0 < j := lt_of_lt_of_le zero_lt_one hj
  have hj2 : j ≤ 2 := by linarith
  have hq3 : q < 3 := by linarith [h.small]
  have hP : 0 ≤ P q := by unfold P; positivity
  have hP1 : P q ≤ 1 :=
    (h.thermal.trans_eq (H.time_two h.size.twice h.time).symm).trans
      (Law.moment_le_one _ (by norm_num))
  obtain ⟨v, hqv, hv4, hvP, hs⟩ := slope_step h.positive h.small hj hJ
  have hv := h.positive.trans_le hqv
  have hv3 : v < 3 := by linarith
  obtain ⟨hpos, hdec, hpot, hcross⟩ := potential_step h.positive h.small hj hJ hv hs
  -- Widen first. The use of a common endpoint estimate avoids the need
  -- to form a spatial law on a ring of odd half length.
  have across (L : ℕ) (hL : RingSize L) (lo : 2*w ≤ L) (hi : L ≤ 2*(w+2)) :
      P v ≤ D.T L B := by
    refine hvP.trans ?_
    rw [← m_eq h.positive]
    exact H.interpolate h.size hW hL h.time hj hj2 he lo hi hP hP1
      h.thermal h.spatial (valid_triple _ h.positive hq3)
  constructor
  · intro L hL lo hi
    rw [div_lt_iff₀ h.time, mul_comm]
    exact hcross.trans_le (H.gap_of_purity hL h.time hv hv3 (across L hL lo hi))
  · -- Dilating time first gives the other intermediate purity.
    have other : P v ≤ D.S w (j*B) := by
      refine hvP.trans ?_
      rw [← m_eq h.positive]
      exact H.time_cross h.size h.time hj hj2 hP h.thermal h.spatial
        (valid_triple _ h.positive hq3)
    have ht := mul_pos hj0 h.time
    refine ⟨j*B, 3 * (v/3)^j,
      ⟨hW, h.large.trans (Nat.le_add_right _ _), ht, hpos, hdec.trans h.small, ?_, ?_⟩, ?_⟩
    · rw [← A_eq hv]
      exact H.time_direct hW h.time hj hj2 (across _ hW.twice (by omega) le_rfl)
        (valid_triple _ hv hv3)
    · rw [← A_eq hv]
      exact H.width_direct h.size hW ht hj hj2 he other (valid_triple _ hv hv3)
    · rw [div_le_div_iff₀ h.time ht, ← mul_assoc, mul_comm (Phi q)]
      exact mul_le_mul_of_nonneg_right hpot h.time.le

private theorem cover_steps (H : Scaling D) (hL : RingSize L) (k : ℕ)
    (h : Ready D w B q) (lo : 2*w ≤ L) (hi : L ≤ 2*w + 4*k) :
    Phi q / B < D.gap L := by
  induction k generalizing w B q with
  | zero => exact (advance H h).1 L hL lo (by omega)
  | succ k ih =>
    obtain ⟨here, B', q', h', hmono⟩ := advance H h
    rcases le_or_gt L (2*(w+2)) with stop | next
    · exact here L hL lo stop
    · exact hmono.trans_lt (ih h' next.le (by omega))

/-- The terminal pair of finite purities controls *all* subsequent even
physical lengths. The constant is independent of the queried length. -/
theorem all_even (H : Scaling D) (h : Ready D w B q) (hL : RingSize L)
    (lo : 2*w ≤ L) : Phi q / B < D.gap L :=
  cover_steps H hL L h lo (by omega)

end Ready
end Haldane
