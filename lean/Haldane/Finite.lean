import Haldane.Pressure
import Haldane.StartBounds
import Haldane.Links
import Haldane.Aspect
import Haldane.Certificates.Case1
import Haldane.Certificates.Case2
import Haldane.Certificates.Case3

/-! The finite part ends at one of three explicitly certified rectangles.
No assumption on the truth of the arithmetic tests appears in the result. -/
namespace Haldane.Cert
variable {D : Data}

theorem Chain.sound {cap beta : ℕ} {a b : Point} {z : ℝ} (ch : Chain cap beta a b)
    (H : Axes D) (st : Settings z cap beta) (ha : Reached D z a) : Reached D z b := by
  induction ch with
  | refl => exact ha
  | step h => exact link_sound H st h ha
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ ha)

theorem finite_cases (H : Axes D) (I : Inputs D) :
    Reached D (1210 / 452) Case1.finish ∨
    Reached D (2184 / 838) Case2.finish ∨
    Reached D (4114 / 1632) Case3.finish := by
  rcases start_cases H I first_test row_test1 row_test2 row_test3 with
    ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
  · left
    refine Case1.chain.sound H settings1 ?_
    have hr := entry_sound H (B := 1210) (by norm_num)
      (by norm_num [Case1.initial, RingSize, Nat.even_iff])
      (by norm_num [Case1.initial, val, M] at hp ⊢; exact hp)
      (by norm_num [Case1.initial, val, M] at hs ⊢; exact hs) Case1.entry
    simpa only [Case1.start, Nat.cast_ofNat] using hr
  · right; left
    refine Case2.chain.sound H settings2 ?_
    have hr := entry_sound H (B := 2184) (by norm_num)
      (by norm_num [Case2.initial, RingSize, Nat.even_iff])
      (by norm_num [Case2.initial, val, M] at hp ⊢; exact hp)
      (by norm_num [Case2.initial, val, M] at hs ⊢; exact hs) Case2.entry
    simpa only [Case2.start, Nat.cast_ofNat] using hr
  · right; right
    refine Case3.chain.sound H settings3 ?_
    have hr := entry_sound H (B := 4114) (by norm_num)
      (by norm_num [Case3.initial, RingSize, Nat.even_iff])
      (by norm_num [Case3.initial, val, M] at hp ⊢; exact hp)
      (by norm_num [Case3.initial, val, M] at hs ⊢; exact hs) Case3.entry
    simpa only [Case3.start, Nat.cast_ofNat] using hr

end Haldane.Cert
