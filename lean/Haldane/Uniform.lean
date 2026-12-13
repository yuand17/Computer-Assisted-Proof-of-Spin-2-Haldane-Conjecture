import Haldane.Finite
import Haldane.Tail
import Haldane.Spectra

/-!
# A strict common margin for every even length

The width w and time B selected by the finite checks satisfy w ≤ B < 120000.
Thus 1/B also works throughout the prefix by the physical gap floor 2/L.
-/
namespace Haldane
open Real

variable {D : Data}

theorem finite_to_infinite (H : Axes D) {w : ℕ} {B : ℝ}
    (hw : RingSize w) (hwB : (w : ℝ) ≤ B)
    (hp : P (1/10) ≤ D.T (2*w) B) (hs : P (1/10) ≤ D.S w B) :
    ∀ L : ℕ, RingSize L → 1/B < D.gap L := by
  have hB := hw.pos.trans_le hwB
  have hr : Ready D w B (1/10) (1/B) := by
    refine ⟨hw, hB, by norm_num, le_rfl, ?_, hp, hs⟩
    rw [mul_one_div_cancel hB.ne']
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by norm_num)).mpr
      (Real.exp_one_lt_three.trans (by norm_num)))
  intro L hL
  rcases lt_or_ge L (2*w) with hlt | hge
  · refine lt_of_lt_of_le ?_ (H.floor hL)
    rw [div_lt_div_iff₀ hB hL.pos, one_mul]
    have : (L : ℝ) < 2 * (w : ℝ) := by exact_mod_cast hlt
    linarith only [this, hwB]
  · exact hr.all_even H.toScaling hL hge

namespace Cert

private theorem terminal {z : ℝ} {a : Point} (r : AtPoint D z a)
    (hw : (a.w : ℝ) ≤ z*a.w) (hB : z*a.w < 120000)
    (hp : P (1/10) ≤ val a.p) (hs : P (1/10) ≤ val a.s) :
    ∃ w : ℕ, ∃ B : ℝ, RingSize w ∧ (w:ℝ) ≤ B ∧ B < 120000 ∧
      P (1/10) ≤ D.T (2*w) B ∧ P (1/10) ≤ D.S w B :=
  ⟨a.w, z*a.w, r.1, hw, hB, hp.trans r.2.1, hs.trans r.2.2⟩

theorem terminal_of_inputs (H : Axes D) (I : Inputs D) :
    ∃ w : ℕ, ∃ B : ℝ, RingSize w ∧ (w:ℝ) ≤ B ∧ B < 120000 ∧
      P (1/10) ≤ D.T (2*w) B ∧ P (1/10) ≤ D.S w B := by
  rcases finite_cases H I with h | h | h | h
  · apply terminal h <;> norm_num [Case1.finish, P, val, M]
  · apply terminal h <;> norm_num [Case2.finish, P, val, M]
  · apply terminal h <;> norm_num [Case3.finish, P, val, M]
  · apply terminal h <;> norm_num [Case4.finish, P, val, M]

end Cert

theorem uniform_margin (sp : Spectra D) (I : Inputs D) :
    ∃ b : ℝ, 1/120000 < b ∧ ∀ L : ℕ, RingSize L → b ≤ D.gap L := by
  obtain ⟨w, B, hw, hwB, hB, hp, hs⟩ := Cert.terminal_of_inputs sp.axes I
  exact ⟨1/B, one_div_lt_one_div_of_lt (hw.pos.trans_le hwB) hB,
    fun L hL => (finite_to_infinite sp.axes hw hwB hp hs L hL).le⟩

end Haldane
