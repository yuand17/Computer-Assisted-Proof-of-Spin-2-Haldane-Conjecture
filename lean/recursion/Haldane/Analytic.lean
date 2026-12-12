import Haldane.Spectra
import Haldane.Tail

/-! Standalone analytic tail. The two trace representations suffice for
the continuation. The starting rectangle can come from any method. -/
namespace Haldane

/-- The purely analytic continuation. Both purity tests use the same
numerator. Only the spatial denominator uses the half length. -/
theorem finite_to_infinite {D : Data} (sp : TraceLists D)
    {w : ℕ} {B q : ℝ} (he : Even w) (hw : 2000 ≤ w) (hB : 0 < B)
    (hq : 0 < q) (hsmall : q ≤ 1/10)
    (ht : P q ≤ D.F (2*w) (2*B) / D.F (2*w) B ^ 2)
    (hs : P q ≤ D.F (2*w) (2*B) / D.F w (2*B) ^ 2) :
    ∀ L : ℕ, Even L → 2*w ≤ L → Phi q / B < D.gap L := by
  have hr : Ready D w B q :=
    ⟨⟨by omega, he⟩, hw, hB, hq, by norm_num at hsmall ⊢; exact hsmall, ht, hs⟩
  exact fun _ hL hlo => Ready.all_even sp.scaling hr ⟨by omega, hL⟩ hlo

/-- The invariant yields a positive lower bound on the infimum over
the entire tail, without assuming convergence of the sequence of gaps. -/
theorem tail_inf {D : Data} (sp : TraceLists D)
    {w : ℕ} {B q : ℝ} (he : Even w) (hw : 2000 ≤ w) (hB : 0 < B)
    (hq : 0 < q) (hsmall : q ≤ 1/10)
    (ht : P q ≤ D.F (2*w) (2*B) / D.F (2*w) B ^ 2)
    (hs : P q ≤ D.F (2*w) (2*B) / D.F w (2*B) ^ 2) :
    2.31 / B < Phi q / B ∧
      Phi q / B ≤ sInf (D.gap '' {L : ℕ | Even L ∧ 2*w ≤ L}) := by
  have hq' : q ≤ 0.1 := by norm_num at hsmall ⊢; exact hsmall
  refine ⟨div_lt_div_of_pos_right (potential_plain hq hq') hB,
    le_csInf ⟨D.gap (2*w), 2*w, ⟨even_two_mul w, le_rfl⟩, rfl⟩ ?_⟩
  rintro _ ⟨L, ⟨hL, hlo⟩, rfl⟩
  exact (finite_to_infinite sp he hw hB hq hsmall ht hs L hL hlo).le

end Haldane
