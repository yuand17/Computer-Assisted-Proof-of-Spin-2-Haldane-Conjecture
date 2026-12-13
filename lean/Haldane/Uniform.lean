import Haldane.Finite
import Haldane.Analytic

/-!
# Uniform periodic gap, conditional only on spectral and finite physical inputs

There are two distinct uses of finiteness. A certified sequence reaches a
rectangle where the local invariant applies. After obtaining a *uniform*
margin beyond that rectangle, we take a finite minimum over the prefix.
-/
noncomputable section
namespace Haldane

variable {D : Data}

namespace Cert

private theorem terminal {z : ℝ} {a : Point} (r : Reached D z a)
    (hw : 2000 ≤ a.w) (hz : 0 < z) (hB : z*a.w < 7*6200)
    (hp : P 0.001 ≤ val a.p) (hs : P 0.001 ≤ val a.s) :
    Ready D a.w (z*a.w) 0.001 ∧ Prefix D a.w ∧ z*a.w < 7*6200 := by
  obtain ⟨⟨ha, ht, hS⟩, pre⟩ := r
  exact ⟨⟨ha, hw, mul_pos hz ha.pos, by norm_num, by norm_num,
    hp.trans ht, hs.trans hS⟩, pre, hB⟩

/-- One of the three branches supplies the finite prefix and both
purities at a common, strictly positive time below 43400. -/
theorem terminal_of_inputs (H : Axes D) (I : Inputs D) :
    ∃ w : ℕ, ∃ B : ℝ, Ready D w B 0.001 ∧ Prefix D w ∧ B < 7*6200 := by
  rcases finite_cases H I with h | h | h
  · refine ⟨_, _, terminal h ?_ ?_ ?_ ?_ ?_⟩
    all_goals norm_num [Case1.finish, P, val, M]
  · refine ⟨_, _, terminal h ?_ ?_ ?_ ?_ ?_⟩
    all_goals norm_num [Case2.finish, P, val, M]
  · refine ⟨_, _, terminal h ?_ ?_ ?_ ?_ ?_⟩
    all_goals norm_num [Case3.finish, P, val, M]

end Cert

private theorem finite_margin (f : ℕ → ℝ) (c : ℝ) (n : ℕ)
    (h : ∀ L, RingSize L → L < n → c < f L) :
    ∃ b, c < b ∧ ∀ L, RingSize L → L < n → b ≤ f L := by
  induction n with
  | zero => exact ⟨c + 1, by linarith, fun _ _ hl => by omega⟩
  | succ n ih =>
    obtain ⟨b, hcb, hb⟩ := ih (fun L hv hl => h L hv (by omega))
    by_cases hn : RingSize n
    · refine ⟨min b (f n), lt_min hcb (h n hn (by omega)), ?_⟩
      intro L hv hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | rfl
      · exact (min_le_left _ _).trans (hb L hv hlt)
      · exact min_le_right _ _
    · refine ⟨b, hcb, fun L hv hl => hb L hv ?_⟩
      have : L ≠ n := fun e => hn (e ▸ hv)
      omega

/-- A common lower bound *strictly* greater than 1/6200 exists.
The strictness survives taking the infimum over all even rings. -/
theorem uniform_margin (sp : Spectra D) (I : Inputs D) :
    ∃ b : ℝ, 1/6200 < b ∧ ∀ L : ℕ, RingSize L → b ≤ D.gap L := by
  obtain ⟨w, B, h, pre, hB⟩ := Cert.terminal_of_inputs sp.axes I
  obtain ⟨b, hb, hpre⟩ := finite_margin D.gap (1/6200) (2*w) pre
  have htail : 1/6200 < Phi 0.001 / B := by
    rw [div_lt_div_iff₀ (by norm_num) h.time]
    linarith only [hB, potential_fresh]
  refine ⟨min b (Phi 0.001 / B), lt_min hb htail, ?_⟩
  intro L hL
  rcases lt_or_ge L (2*w) with hlt | hge
  · exact (min_le_left _ _).trans (hpre L hL hlt)
  · exact (min_le_right _ _).trans (Ready.all_even sp.toTraceLists.scaling h hL hge).le

theorem gap_at_length (sp : Spectra D) (I : Inputs D) {L : ℕ} (hL : RingSize L) :
    1/6200 < D.gap L := by
  obtain ⟨b, h, hb⟩ := uniform_margin sp I
  exact h.trans_le (hb L hL)

theorem gap_inf (sp : Spectra D) (I : Inputs D) :
    1/6200 < sInf (D.gap '' {n : ℕ | RingSize n}) := by
  obtain ⟨b, h, hb⟩ := uniform_margin sp I
  refine h.trans_le (le_csInf ⟨D.gap 4, 4, ?_, rfl⟩ ?_)
  · show RingSize 4
    norm_num [RingSize, Nat.even_iff]
  · rintro _ ⟨n, hn, rfl⟩
    exact hb n hn

end Haldane
