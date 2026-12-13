import Haldane.Model.SpinTriplet
import Haldane.Model.SpinFieldLift
import Haldane.Model.SpinComparison
import Haldane.Model.SpinRank

/-!
# From the field and neutral-block inequalities to the full first gap

The Hamiltonian in this file is the five-state isotropic spin-two ring.
All eigenvalues count multiplicities. A field comparison forces every
ground vector into magnetic sector zero. The lowest charged energy
appears at least three times in the full space. The neutral comparison
rules out any additional level below it, including a singlet.
-/

noncomputable section
namespace Haldane.Model
open Matrix

variable {L : ℕ}

theorem charged_multiplicity (hL : 2 ≤ L) :
    3 ≤ Module.finrank ℂ (Module.End.eigenspace (model.hamiltonian L).toEuclideanLin
      (blockBottom L (oneCharge L hL) : ℂ)) := by
  obtain ⟨v,hv,he⟩ := blockBottom_attained L (oneCharge L hL)
  obtain ⟨w,hw,hH,hz⟩ := lift_charge hL _ _ _ hv he
  have h1 : ((oneCharge L hL).val : ℝ) - 2*L = 1 := by
    simp [oneCharge]
  rw [h1, Complex.ofReal_one, one_smul] at hz
  exact triplet_finrank hL w hw hH hz

theorem charged_bound (hL : 2 ≤ L) (hf : FieldFloor L) :
    levels model L 0 + 2 / (L:ℝ) ≤ blockBottom L (oneCharge L hL) := by
  obtain ⟨v,hv,he⟩ := blockBottom_attained L (oneCharge L hL)
  simpa [oneCharge] using hf _ _ v hv he

/-- Restricting a neutral vector to sector zero preserves nonzeroness. -/
private theorem neutral_restrict_ne {v : (Fin L → Fin 5) → ℂ} (hv : v ≠ 0)
    (hzero : ∀ σ, occupation σ ≠ zeroCharge L → v σ = 0) :
    (fun σ : Sector L (zeroCharge L) => v σ.val) ≠ 0 := by
  intro h
  apply hv
  funext σ
  by_cases he : occupation σ = zeroCharge L
  · exact congrFun h ⟨σ,he⟩
  · exact hzero σ he

/-- The field inequality rules out every nonzero magnetic component
of a ground vector. This does not assume simplicity of the ground. -/
theorem ground_neutral (hL : 2 ≤ L) (hf : FieldFloor L)
    {v : (Fin L → Fin 5) → ℂ}
    (he : magneticHamiltonian L *ᵥ v = (levels model L 0 : ℂ) • v) :
    ∀ σ, occupation σ ≠ zeroCharge L → v σ = 0 := by
  intro σ hσ
  by_contra hne
  have hv : (fun τ : Sector L (occupation σ) => v τ.val) ≠ 0 :=
    fun h => hne (congrFun h ⟨σ,rfl⟩)
  have h := hf (occupation σ) _ _ hv (restrict_sector hL v he)
  have hm : ((occupation σ).val : ℝ) - 2*L ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show (occupation σ).val ≠ 2*L from fun e => hσ (Fin.ext e))
  have hpos : 0 < 2*((occupation σ).val - 2*(L:ℝ))^2 / L := by
    have hl : 0 < L := by omega
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hm)) (by positivity)
  exact (lt_add_of_pos_right _ hpos).not_ge h

private theorem simple_ground (hL : 2 ≤ L) (hf : FieldFloor L)
    (hn : NeutralComparison L hL)
    (h0 : levels model L 0 < blockBottom L (oneCharge L hL)) :
    levels model L 0 < levels model L 1 := by
  apply simple_lowest hL
  intro v w hv hev hew
  by_cases hw : w = 0
  · exact ⟨0, by rw [hw, zero_smul]⟩
  have hv0 := ground_neutral hL hf hev
  have hw0 := ground_neutral hL hf hew
  obtain ⟨_, c, hc⟩ := span_of_last_only (magneticBlock_isHermitian L (zeroCharge L)) hn
    h0 h0 _ _ (neutral_restrict_ne hv hv0) (neutral_restrict_ne hw hw0)
    (restrict_sector hL v hev) (restrict_sector hL w hew)
  refine ⟨c, ?_⟩
  funext σ
  by_cases hσ : occupation σ = zeroCharge L
  · exact congrFun hc ⟨σ,hσ⟩
  · simp [hv0 σ hσ, hw0 σ hσ]

private theorem neutral_level (hL : 2 ≤ L) {i : ℕ} (hi : i < 5^L) :
    ∃ v : Sector L (zeroCharge L) → ℂ, v ≠ 0 ∧
      magneticBlock L (zeroCharge L) *ᵥ v = (levels model L i : ℂ) • v := by
  obtain ⟨w,hw,he,hq⟩ := neutral_exists_level hL hi
  have h0 (σ) (hs : occupation σ ≠ zeroCharge L) : w σ = 0 := by
    apply hq
    intro h
    unfold magnetization at h
    apply hs
    apply Fin.ext
    change (occupation σ).val = 2 * L
    omega
  exact ⟨_, neutral_restrict_ne hw h0, restrict_sector hL w he⟩

/-- No separate simplicity or triplet hypothesis is needed. -/
theorem full_order_at (hL : RingSize L) (hf : FieldFloor L)
    (hn : NeutralComparison L (by have := hL.1; omega)) :
    2 / (L:ℝ) ≤ levels model L 1 - levels model L 0 ∧
    levels model L 2 = levels model L 1 ∧ levels model L 3 = levels model L 1 := by
  have h2 : 2 ≤ L := by have := hL.1; omega
  have hc := charged_bound h2 hf
  have h0 : levels model L 0 < blockBottom L (oneCharge L h2) :=
    (lt_add_of_pos_right _ (div_pos (by norm_num) hL.pos)).trans_le hc
  have hs := simple_ground h2 hf hn h0
  have hr := charged_multiplicity h2
  have hfirst : levels model L 1 = blockBottom L (oneCharge L h2) := by
    apply le_antisymm (first_le_of_finrank h2 hr)
    by_contra! hlt
    have hd : 1 < (5:ℕ)^L := by
      have := Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) h2
      omega
    obtain ⟨v,hv,hev⟩ := neutral_level h2 (i := 0) (by positivity)
    obtain ⟨w,hw,hew⟩ := neutral_level h2 hd
    exact hs.ne (span_of_last_only _ hn h0 hlt v w hv hw hev hew).1
  rw [← hfirst] at hc hr
  exact ⟨by linarith only [hc], triplet_levels model hL hs hr⟩

theorem physicalOrder_of_blocks (hf : ∀ L, RingSize L → FieldFloor L)
    (hn : ∀ L (hL : RingSize L), NeutralComparison L (by have := hL.1; omega)) :
    SpinTwo.PhysicalOrder 1 (levels model) where
  floor h := by simpa only [mul_one] using (full_order_at h (hf _ h) (hn _ h)).1
  leastExcited := levels_leastExcited model
  second h := (full_order_at h (hf _ h) (hn _ h)).2.1
  third h := (full_order_at h (hf _ h) (hn _ h)).2.2

end Haldane.Model
