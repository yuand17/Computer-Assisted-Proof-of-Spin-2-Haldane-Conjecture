import Haldane.Damping
import Haldane.Seeds

/-!
# From the finite input bounds to four possible starting corners

The pressure bound is propagated only on the branch with a strictly smaller
child deficit. In the complementary branch the unrounded excess at time τ
is available for damping, while the parent envelope at time 2B controls the
spatial denominator. No ordering of deficits at consecutive sizes is needed.
-/
namespace Haldane
open Real

/-- An upper bound for the shifted trace valid from time u onwards. -/
def Envelope (D : Data) (n : ℕ) (a v u : ℝ) : Prop :=
  ∀ t : ℝ, u ≤ t → D.F n t ≤ exp (t * a) * (1 + v * exp (-2 * t / n))

private theorem ratio_bound {f g x y : ℝ} (hf : 0 < f) (hx : 0 < x)
    (h : f ^ 2 ≤ x * y) (hg : x ≤ g) :
    1 / y ≤ g / f ^ 2 := by
  have hf2 := pow_pos hf 2
  have hy := pos_of_mul_pos_right (hf2.trans_le h) hx.le
  rw [div_le_div_iff₀ hy hf2, one_mul]
  exact h.trans (mul_le_mul_of_nonneg_right hg hy.le)

variable {D : Data} (H : Axes D)
include H

/-- Use a single bound and the energy at that size to control all later times. -/
theorem envelope_of_anchor {n : ℕ} {a v u : ℝ} (hn : RingSize n) (hu : 0 < u)
    (ha : D.a n ≤ a)
    (hF : D.F n u ≤ exp (u * a) * (1 + v * exp (-2 * u / n))) :
    Envelope D n a v u := by
  intro t ht
  apply (H.pressure hn hu ht hF ha).trans_eq
  rw [mul_right_comm (exp (u * a)) _ (exp (-u * a)), ← exp_add,
    show u * a + -u * a = 0 by ring, exp_zero, one_mul, add_sub_cancel_left,
    mul_assoc v, ← exp_add,
    show -2 * u / (n : ℝ) + -2 * (t - u) / (n : ℝ) = -2 * t / (n : ℝ) by ring]

/-- At the anchor, even the linear lower Taylor bound suffices.
Using the shifted ground energy only requires exp(T/4440) ≥ 1. -/
theorem initial_envelope (I : Inputs D) :
    Envelope D 296 (1/4440) 5000 (23/4) := by
  have hn : RingSize 296 := by norm_num [RingSize, Nat.even_iff]
  apply envelope_of_anchor H hn (by norm_num) I.energy296
  have h₁ := Real.one_le_exp (show (0:ℝ) ≤ 23/4 * (1/4440) by norm_num)
  have h₂ := Real.add_one_le_exp ((-2:ℝ) * (23/4) / 296)
  rw [Nat.cast_ofNat]
  refine I.pressure.trans ?_
  calc
    (4800:ℝ) ≤ 1 * (1 + 5000 * (-2 * (23/4) / 296 + 1)) := by norm_num
    _ ≤ _ := by gcongr

/-- A row is exhaustive even when the new deficit equals its threshold.
The upper coefficient V is needed only for passing to the next row. -/
theorem pressure_step {n : ℕ} {a u v d τ B V p s : ℝ}
    (hn : RingSize n) (hτ : 0 < τ) (hu : u ≤ τ) (hB : τ ≤ B)
    (hE : Envelope D n a v u) (row : RowTest n v d τ B V p s) :
    (p ≤ D.T (2 * n) B ∧ s ≤ D.S n B) ∨
    (D.a (2 * n) < 2 * a - d ∧ Envelope D (2 * n) (2 * a - d) V τ) := by
  have hB0 := hτ.trans_le hB
  have h2B : 0 < 2 * B := by positivity
  have hsq (t : ℝ) (ht : 0 < t) (hut : u ≤ t) :
      D.F n t ^ 2 ≤ exp (t * (2 * a - d)) * (1 + excess n v d t) := by
    apply (pow_le_pow_left₀ (H.pos hn ht).le (hE t hut) 2).trans_eq
    rw [excess, add_sub_cancel, mul_pow, sq (exp _), ← exp_add, ← mul_assoc,
      ← exp_add, show t * (2 * a - d) + t * d = t * a + t * a by ring]
  have hchild := H.space_le hn hn.twice hτ (by norm_num : (1 : ℝ) ≤ 2)
    (by push_cast; ring)
  rw [Real.rpow_two] at hchild
  have hc := hchild.trans (hsq τ hτ hu)
  rcases lt_or_ge (D.a (2 * n)) (2 * a - d) with ha | ha
  · right
    refine ⟨ha, envelope_of_anchor H hn.twice hτ ha.le (hc.trans ?_)⟩
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply add_le_add_right
    rw [show -2 * τ / (↑(2 * n) : ℝ) = -(τ / n) by push_cast; ring,
      exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact row.1
  left
  have hground := H.ground_le hn.twice h2B
  constructor
  · -- Damping uses the unrounded child excess and the actual child ground.
    have hτc : D.F (2 * n) τ / exp (τ * D.a (2 * n)) - 1 ≤ excess n v d τ := by
      rw [sub_le_iff_le_add', div_le_iff₀ (exp_pos _), mul_comm _ (exp _)]
      have hm := nonneg_of_mul_nonneg_right ((H.pos hn.twice hτ).le.trans hc) (exp_pos _)
      exact hc.trans (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hτ.le)) hm)
    have hr := (H.damping hn.twice hτ hB).trans
      (mul_le_mul_of_nonneg_left hτc (exp_pos _).le)
    rw [show -2 * (B - τ) / (↑(2 * n) : ℝ) = (τ - B) / n by push_cast; ring,
      mul_comm (exp _), sub_le_iff_le_add', div_le_iff₀ (exp_pos _),
      mul_comm _ (exp (B * D.a (2 * n)))] at hr
    have hr2 := pow_le_pow_left₀ (H.pos hn.twice hB0).le hr 2
    rw [mul_pow, sq (exp _), ← exp_add, ← two_mul, ← mul_assoc] at hr2
    exact row.2.1.trans (ratio_bound (H.pos hn.twice hB0) (exp_pos _) hr2 hground)
  · -- The spatial denominator has width n, so it uses the parent coefficient.
    have hr := hsq (2 * B) h2B (by linarith)
    rw [excess, add_sub_cancel, show -2 * (2 * B) = -4 * B by ring] at hr
    exact row.2.2.trans (ratio_bound (H.pos hn h2B) (exp_pos _) hr
      ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha h2B.le)).trans hground))

/-- The four cases exhaust the deficits. In the last continuation
the computed threshold is zero, in contradiction with energy4736. -/
theorem start_cases (I : Inputs D)
    (r1 : RowTest 296 5000 (189/592000) 1500.72 1598.4 210 (264270/1000000) (360376/1000000))
    (r2 : RowTest 592 210 (23/118400) 2072 2545.6 38 (441682/1000000) (371942/1000000))
    (r3 : RowTest 1184 38 (1/9250) 3149.44 4144 14 (494723/1000000) (408172/1000000))
    (r4 : RowTest 2368 14 (1/17760) 5185.92 7340.8 8 (555164/1000000) (437454/1000000)) :
    Starts D := by
  have hn : RingSize 296 := by norm_num [RingSize, Nat.even_iff]
  have e1 := initial_envelope H I
  rcases pressure_step H hn (by norm_num) (by norm_num) (by norm_num) e1 r1 with
    g1 | ⟨_, e2⟩
  · left; exact g1
  rcases pressure_step H hn.twice (by norm_num) (by norm_num) (by norm_num) e2 r2 with
    g2 | ⟨_, e3⟩
  · right; left; exact g2
  rcases pressure_step H hn.twice.twice (by norm_num) (by norm_num) (by norm_num) e3 r3 with
    g3 | ⟨_, e4⟩
  · right; right; left; exact g3
  rcases pressure_step H hn.twice.twice.twice (by norm_num) (by norm_num) (by norm_num) e4 r4 with
    g4 | ⟨ha, e5⟩
  · right; right; right; exact g4
  norm_num at ha
  exact False.elim (ha.not_ge I.energy4736)

end Haldane
