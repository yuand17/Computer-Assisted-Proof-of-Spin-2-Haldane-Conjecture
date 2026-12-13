import Haldane.Pressure
import Haldane.StartBounds
import Haldane.Links
import Haldane.Aspect
import Haldane.Certificates.Case1
import Haldane.Certificates.Case2
import Haldane.Certificates.Case3
import Haldane.Certificates.Case4

/-! The finite part ends at one of four explicitly certified rectangles.
No assumption on the truth of the arithmetic tests appears in the result. -/
namespace Haldane.Cert
variable {D : Data}

theorem Chain.sound {cap : ℕ} {a b : Point} {z : ℝ} (ch : Chain cap a b)
    (H : Axes D) (st : Settings z cap) (ha : AtPoint D z a) : AtPoint D z b := by
  induction ch with
  | refl => exact ha
  | step h => exact link_sound H st h ha
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ ha)

theorem finite_cases (H : Axes D) (I : Inputs D) :
    AtPoint D (1598.4 / 444) Case1.finish ∨
    AtPoint D (2545.6 / 888) Case2.finish ∨
    AtPoint D (4144 / 1540) Case3.finish ∨
    AtPoint D (7340.8 / 2842) Case4.finish := by
  rcases start_cases H I row_test1 row_test2 row_test3 row_test4 with
    ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
  · left
    refine Case1.chain.sound H settings1 ?_
    have hr := entry_sound H (B := 1598.4) (by norm_num)
      (by norm_num [Case1.initial, RingSize, Nat.even_iff])
      (by norm_num [Case1.initial, val, M] at hp ⊢; exact hp)
      (by norm_num [Case1.initial, val, M] at hs ⊢; exact hs) Case1.entry
    simpa only [Case1.start, Nat.cast_ofNat] using hr
  · right; left
    refine Case2.chain.sound H settings2 ?_
    have hr := entry_sound H (B := 2545.6) (by norm_num)
      (by norm_num [Case2.initial, RingSize, Nat.even_iff])
      (by norm_num [Case2.initial, val, M] at hp ⊢; exact hp)
      (by norm_num [Case2.initial, val, M] at hs ⊢; exact hs) Case2.entry
    simpa only [Case2.start, Nat.cast_ofNat] using hr
  · right; right; left
    refine Case3.chain.sound H settings3 ?_
    have hr := entry_sound H (B := 4144) (by norm_num)
      (by norm_num [Case3.initial, RingSize, Nat.even_iff])
      (by norm_num [Case3.initial, val, M] at hp ⊢; exact hp)
      (by norm_num [Case3.initial, val, M] at hs ⊢; exact hs) Case3.entry
    simpa only [Case3.start, Nat.cast_ofNat] using hr
  · right; right; right
    refine Case4.chain.sound H settings4 ?_
    have hr := entry_sound H (B := 7340.8) (by norm_num)
      (by norm_num [Case4.initial, RingSize, Nat.even_iff])
      (by norm_num [Case4.initial, val, M] at hp ⊢; exact hp)
      (by norm_num [Case4.initial, val, M] at hs ⊢; exact hs) Case4.entry
    simpa only [Case4.start, Nat.cast_ofNat] using hr

end Haldane.Cert
