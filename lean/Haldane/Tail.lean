import Haldane.Interpolation
import Haldane.Direct

/-!
# Doubling with an invariant rate

For q ≤ 1/10 the intermediate purity is at least P(3q). Doubling on
the remaining axis replaces q by 3q². Thus the logarithmic allowance
log(1/(3q)) doubles along with the time, at no loss of rate.
-/
namespace Haldane
open Real

private theorem double_cross {q : ℝ} (hq : 0 < q) (hs : q ≤ 1/10) :
    P (3*q) ≤ m q 2 := by
  have h2 := mul_le_mul_of_nonneg_left hs hq.le
  have h3 := mul_le_mul_of_nonneg_left hs (sq_nonneg q)
  have h4 := mul_le_mul_of_nonneg_left hs (pow_nonneg hq.le 3)
  have hp : (1 + q)^4 ≤ 1 + 5*q := by
    linarith only [h2, h3, h4, hq]
  rw [P, m, show (2:ℝ)*2 = 4 by norm_num, rpow_ofNat, rpow_ofNat,
      div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (1 + (3*q)^2/3) * (1 + 5*q) := by gcongr
    _ ≤ 1 * (1 + 3*q)^2 := by linarith only [h3, hq, sq_nonneg q]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

structure Ready (D : Data) (w : ℕ) (B q c : ℝ) : Prop where
  size : RingSize w
  time : 0 < B
  positive : 0 < q
  small : q ≤ 1/10
  rate : B * c ≤ log (1 / (3*q))
  thermal : P q ≤ D.T (2*w) B
  spatial : P q ≤ D.S w B

namespace Ready
variable {D : Data} {w L : ℕ} {B q c : ℝ}

/-- The intermediate thermal estimate covers all intervening even lengths,
including lengths with odd half-length. The two final estimates use the
two different orders of changing the axes. -/
theorem advance (H : Scaling D) (h : Ready D w B q c) :
    (∀ L : ℕ, RingSize L → 2*w ≤ L → L ≤ 2*(2*w) → c < D.gap L) ∧
    Ready D (2*w) (2*B) (3*q^2) c := by
  have hq := h.positive
  have hs := h.small
  have hB := h.time
  have hq3 : q < 3 := by linarith
  have hv : 0 < 3*q := by positivity
  have hv3 : 3*q < 3 := by linarith
  have hp : 0 ≤ P q := by unfold P; positivity
  have hp1 : P q ≤ 1 :=
    (h.thermal.trans_eq (H.time_two h.size.twice hB).symm).trans
      (Law.moment_le_one _ (by norm_num))
  have hc := double_cross hq hs
  rw [← m_eq hq] at hc
  have he : ((2*w:ℕ) : ℝ) = 2 * w := by push_cast; rfl
  have hj : (1:ℝ) ≤ 2 := by norm_num
  have across (L : ℕ) (hL : RingSize L) (lo : 2*w ≤ L) (hi : L ≤ 2*(2*w)) :
      P (3*q) ≤ D.T L B :=
    hc.trans (H.interpolate h.size h.size.twice hL hB hj le_rfl he lo hi hp hp1
      h.thermal h.spatial (valid_triple _ hq hq3))
  constructor
  · intro L hL lo hi
    apply (mul_lt_mul_iff_right₀ hB).mp
    refine h.rate.trans_lt (lt_of_lt_of_le ?_
      (H.gap_of_purity hL hB hv hv3 (across L hL lo hi)))
    exact log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) hv)
  have other : P (3*q) ≤ D.S w (2*B) :=
    hc.trans (H.time_cross h.size hB hj le_rfl hp h.thermal h.spatial
      (valid_triple _ hq hq3))
  have hA : A (3*q) (3*q / 3) 2 = P (3*q^2) := by
    rw [A_eq hv, rpow_two, show 3*q / 3 = q by ring]
  refine ⟨h.size.twice, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · rw [show (1 : ℝ) / (3 * (3*q^2)) = (1 / (3*q))^2 by ring, log_pow,
      mul_assoc, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left h.rate (by norm_num)
  · rw [← hA]
    exact H.time_direct h.size.twice hB hj le_rfl
      (across _ h.size.twice.twice (by omega) le_rfl) (valid_triple _ hv hv3)
  · rw [← hA]
    exact H.width_direct h.size h.size.twice (by positivity) hj le_rfl he
      other (valid_triple _ hv hv3)

private theorem cover_steps (H : Scaling D) (hL : RingSize L) (k : ℕ)
    (h : Ready D w B q c) (lo : 2*w ≤ L) (hi : L ≤ 2*w + k) :
    c < D.gap L := by
  induction k generalizing w B q with
  | zero => exact (advance H h).1 L hL lo (by omega)
  | succ k ih =>
    obtain ⟨here, next⟩ := advance H h
    rcases le_or_gt L (2*(2*w)) with stop | go
    · exact here L hL lo stop
    · have := h.size.1
      exact ih next go.le (by omega)

theorem all_even (H : Scaling D) (h : Ready D w B q c) (hL : RingSize L)
    (lo : 2*w ≤ L) : c < D.gap L :=
  cover_steps H hL L h lo (by omega)

end Ready
end Haldane
