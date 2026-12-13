import Haldane.Model.SpinLadder
import Haldane.Model.CheckerIndex
import Haldane.Model.SpinSector
import Haldane.Model.SpinMarshall

/-!
# An exact singlet test vector from a covering by dimers

The even and odd site of each pair have complementary magnetic digits.
In the signed basis the coefficients are all 0 or 1. In the original
basis the two possible ways of raising a given pair have opposite signs.
-/

noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps

variable {p : ℕ}

private abbrev leftEnd (i : Fin p) := parityEquiv p (.inl i)
private abbrev rightEnd (i : Fin p) := parityEquiv p (.inr i)

private theorem ends_ne (i j : Fin p) : leftEnd i ≠ rightEnd j :=
  (parityEquiv p).injective.ne (by simp)

private def paired (σ : Fin (2*p) → Fin 5) : Prop :=
  ∀ i : Fin p, σ (leftEnd i) = (σ (rightEnd i)).rev

open scoped Classical in
private def pairVector (σ : Fin (2*p) → Fin 5) : ℂ := if paired σ then 1 else 0

private theorem paired_neutral {σ : Fin (2*p) → Fin 5} (h : paired σ) :
    occupation σ = zeroCharge (2*p) := by
  apply Fin.ext
  change (∑ j, (σ j).val) = 2*(2*p)
  rw [← Equiv.sum_comp (parityEquiv p), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have each (i : Fin p) : (σ (leftEnd i)).val + (σ (rightEnd i)).val = 4 := by
    rw [h i, Fin.rev_add_cast]
  change (∑ i : Fin p, ((σ (leftEnd i)).val + (σ (rightEnd i)).val)) = _
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem raising_cross (a b : Fin 5) : raising a b.rev = raising b a.rev := by
  fin_cases a <;> fin_cases b <;> norm_num [raising, Fin.rev]

private theorem pairVector_flip (σ : Fin (2*p) → Fin 5) (i : Fin p) :
    pairVector (Function.update σ (leftEnd i) (σ (rightEnd i)).rev) =
      pairVector (Function.update σ (rightEnd i) (σ (leftEnd i)).rev) := by
  have h : paired (Function.update σ (leftEnd i) (σ (rightEnd i)).rev) ↔
      paired (Function.update σ (rightEnd i) (σ (leftEnd i)).rev) := by
    apply forall_congr'
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Function.update_of_ne (ends_ne i i).symm,
        Function.update_of_ne (ends_ne i i), Fin.rev_rev]
    have hl : leftEnd j ≠ leftEnd i := (parityEquiv p).injective.ne (by simp [hj])
    have hr : rightEnd j ≠ rightEnd i := (parityEquiv p).injective.ne (by simp [hj])
    rw [Function.update_of_ne hl, Function.update_of_ne hr,
      Function.update_of_ne (ends_ne i j).symm, Function.update_of_ne (ends_ne j i)]
  unfold pairVector
  split_ifs <;> tauto

private theorem signed_pair_cancel (hL : 2 ≤ 2*p) (he : Even (2*p))
    (σ : Fin (2*p) → Fin 5) (i : Fin p) :
    (siteOp (leftEnd i) raising *ᵥ signMatrix (2*p) *ᵥ pairVector) σ +
    (siteOp (rightEnd i) raising *ᵥ signMatrix (2*p) *ᵥ pairVector) σ = 0 := by
  let j := leftEnd i
  let k := rightEnd i
  let a := σ j
  let b := σ k
  let δ := Function.update σ j b.rev
  let τ := Function.update σ k a.rev
  have hjk : j ≠ k := ends_ne i i
  have hleft (x : Fin 5) (hx : x ≠ b.rev) : pairVector (Function.update σ j x) = 0 := by
    have h : ¬ paired (Function.update σ j x) := by
      intro h
      have ht : Function.update σ j x j = (Function.update σ j x k).rev := h i
      rw [Function.update_self, Function.update_of_ne hjk.symm] at ht
      exact hx ht
    simp [pairVector, h]
  have hright (x : Fin 5) (hx : x ≠ a.rev) : pairVector (Function.update σ k x) = 0 := by
    have h : ¬ paired (Function.update σ k x) := by
      intro h
      have ht : Function.update σ k x j = (Function.update σ k x k).rev := h i
      rw [Function.update_self, Function.update_of_ne hjk] at ht
      exact hx (by rw [show a = x.rev from ht, Fin.rev_rev])
    simp [pairVector, h]
  rw [siteOp_mulVec_apply, siteOp_mulVec_apply]
  simp only [signMatrix, mulVec_diagonal]
  rw [Finset.sum_eq_single b.rev, Finset.sum_eq_single a.rev]
  · change raising a b.rev * ((subSign δ : ℂ) * pairVector δ) +
      raising b a.rev * ((subSign τ : ℂ) * pairVector τ) = 0
    have hp : pairVector δ = pairVector τ := pairVector_flip σ i
    rw [← raising_cross a b, hp]
    by_cases ha : a.val = b.rev.val + 1
    · have hb : b.val = a.rev.val + 1 := by simp only [Fin.rev] at ha ⊢; omega
      have hs : subSign δ * subSign τ = -1 := by
        apply subSign_change hL he δ τ j k (parity_next_even i).symm
        · intro l hlj hlk
          simp [δ, τ, Function.update_of_ne hlj, Function.update_of_ne hlk]
        · right
          simp only [δ, τ, Function.update_self, Function.update_of_ne hjk]
          exact ha
        · left
          simp only [δ, τ, Function.update_self, Function.update_of_ne hjk.symm]
          exact hb
      have heq : subSign δ = -subSign τ := by
        calc
          subSign δ = (subSign δ * subSign τ) * subSign τ := by
            rw [mul_assoc, ← sq, subSign_sq, mul_one]
          _ = _ := by rw [hs, neg_one_mul]
      rw [heq, Complex.ofReal_neg, neg_mul, mul_neg, neg_add_cancel]
    · rw [raising_zero ha, zero_mul, zero_mul, add_zero]
  · intro x _ hx
    rw [hright x hx, mul_zero, mul_zero]
  · simp
  · intro x _ hx
    rw [hleft x hx, mul_zero, mul_zero]
  · simp

private theorem paired_singlet (hL : 2 ≤ 2*p) (he : Even (2*p)) :
    signedPlus (2*p) *ᵥ pairVector = 0 := by
  have h : siteSum raising (2*p) *ᵥ signMatrix (2*p) *ᵥ pairVector = 0 := by
    funext σ
    rw [siteSum, Matrix.sum_mulVec, Finset.sum_apply, ← Equiv.sum_comp (parityEquiv p),
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => signed_pair_cancel hL he σ i
  rw [signedPlus, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero]

/-- A nonzero nonnegative test vector supported on charge zero and
annihilated by the signed total raising operator. -/
theorem singlet_test (L : ℕ) (hL : 2 ≤ L) (he : Even L) :
    ∃ v : (Fin L → Fin 5) → ℂ, signedPlus L *ᵥ v = 0 ∧
      (∀ i, occupation i ≠ zeroCharge L → v i = 0) ∧
      (∀ i, v i = 0 ∨ v i = 1) ∧ ∃ i, v i = 1 := by
  obtain ⟨p,hp⟩ := he
  rw [← two_mul] at hp
  subst L
  refine ⟨pairVector, paired_singlet hL (even_two_mul p), ?_, ?_, ?_⟩
  · intro i hi
    have hn : ¬paired i := fun h => hi (paired_neutral h)
    simp [pairVector, hn]
  · intro i
    unfold pairVector
    split <;> simp
  · refine ⟨fun _ => 2, ?_⟩
    have h : paired (p := p) (fun _ => 2) := fun _ => (by decide : (2 : Fin 5) = (2 : Fin 5).rev)
    simp [pairVector, h]

/-- A vector positive on the neutral sector has nonzero overlap with a
signed singlet. In particular it cannot be in the range of lowering. -/
theorem singlet_overlap {L : ℕ} (hL : 2 ≤ L) (he : Even L)
    (x : Slice L → ℂ) (hx : ∀ i : Sector L (zeroCharge L), 0 < (x i.val).re) :
    ¬ ∃ w, x = (signedPlus L)ᴴ *ᵥ w := by
  obtain ⟨v, hz, hs, hv, i, hi⟩ := singlet_test L hL he
  have hpos (j : Slice L) (hj : v j = 1) : 0 < (star v j * x j).re := by
    have hq : occupation j = zeroCharge L := by
      by_contra h
      exact one_ne_zero (hj.symm.trans (hs j h))
    simpa only [Pi.star_apply, hj, star_one, one_mul] using hx ⟨j,hq⟩
  have hp : 0 < (star v ⬝ᵥ x).re := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_pos' ?_ ⟨i, Finset.mem_univ i, hpos i hi⟩
    intro j _
    rcases hv j with hj | hj
    · simp [hj]
    · exact (hpos j hj).le
  rintro ⟨w,hw⟩
  rw [hw, dotProduct_mulVec, vecMul_conjTranspose, star_star, hz, star_zero, zero_dotProduct,
    Complex.zero_re] at hp
  exact lt_irrefl _ hp

end Haldane.Model
