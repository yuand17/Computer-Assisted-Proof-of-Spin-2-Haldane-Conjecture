import Haldane.Model.MinorBits
import Haldane.Model.StableEmbedding
import Haldane.Model.StrandGate

/-!
# Exchange on two strands with all other strands held fixed

The two transverse products transport one occupied bit in opposite directions.
The rows and columns agree off the pair. Their diagonal coefficient is the
product of the two spin-half longitudinal components.
-/
noncomputable section
namespace Haldane.Model.Minor
open Haldane.Stable Matrix

variable {ι : Type} [DecidableEq ι] {p q : ι} {S T : Finset ι}

private lemma lower_entry (a : ι) (X Y : Finset ι) :
    bitMinus a X Y = if a ∉ X ∧ Y = insert a X then 1 else 0 := by
  have eq : a ∈ Y ∧ X = Y.erase a ↔ a ∉ X ∧ Y = insert a X := by
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨Finset.notMem_erase _ _, (Finset.insert_erase h).symm⟩
    · rintro ⟨h, rfl⟩
      exact ⟨Finset.mem_insert_self _ _, (Finset.erase_insert h).symm⟩
  rw [bitMinus, conjTranspose_apply, bitPlus, of_apply, apply_ite (star : ℂ → ℂ),
    star_one, star_zero]
  simp only [eq]

private lemma away_iff :
    S \ {p,q} = T \ {p,q} ↔ ∀ k, k ≠ p → k ≠ q → (k ∈ S ↔ k ∈ T) := by
  constructor
  · intro h k h₁ h₂
    simpa [h₁,h₂] using Finset.ext_iff.mp h k
  · intro h
    ext k
    by_cases h₁ : k = p
    · simp [h₁]
    by_cases h₂ : k = q
    · simp [h₂]
    simp [h₁,h₂,h k h₁ h₂]

private lemma erase_iff (hpq : p ≠ q) :
    p ∈ S ∧ q ∈ T ∧ T.erase q = S.erase p ↔
      S \ {p,q} = T \ {p,q} ∧ p ∈ S ∧ q ∉ S ∧ p ∉ T ∧ q ∈ T := by
  rw [away_iff]
  constructor
  · rintro ⟨hp,hq,h⟩
    refine ⟨fun k h₁ h₂ => ?_, hp, ?_, ?_, hq⟩
    · simpa [h₁,h₂] using (Finset.ext_iff.mp h k).symm
    · simpa [hpq.symm] using Finset.ext_iff.mp h q
    · simpa [hpq] using Finset.ext_iff.mp h p
  · rintro ⟨h,hp,hq',hp',hq⟩
    refine ⟨hp,hq,?_⟩
    ext k
    by_cases h₁ : k = p
    · simp [h₁,hp']
    by_cases h₂ : k = q
    · simp [h₂,hq']
    simp [h₁,h₂,h k h₁ h₂]

private lemma insert_iff (hpq : p ≠ q) :
    p ∉ S ∧ q ∉ T ∧ insert q T = insert p S ↔
      S \ {p,q} = T \ {p,q} ∧ p ∉ S ∧ q ∈ S ∧ p ∈ T ∧ q ∉ T := by
  rw [away_iff]
  constructor
  · rintro ⟨hp,hq,h⟩
    refine ⟨fun k h₁ h₂ => ?_, hp, ?_, ?_, hq⟩
    · simpa [h₁,h₂] using (Finset.ext_iff.mp h k).symm
    · simpa [hpq.symm] using Finset.ext_iff.mp h q
    · simpa [hpq] using Finset.ext_iff.mp h p
  · rintro ⟨h,hp,hq',hp',hq⟩
    refine ⟨hp,hq,?_⟩
    ext k
    by_cases h₁ : k = p
    · simp [h₁,hp']
    by_cases h₂ : k = q
    · simp [h₂,hq']
    simp [h₁,h₂,h k h₁ h₂]

variable [Fintype ι]

private lemma plus_minus (hpq : p ≠ q) (S T : Finset ι) :
    (bitPlus p * bitMinus q) S T =
      if S \ {p,q} = T \ {p,q} ∧ p ∈ S ∧ q ∉ S ∧ p ∉ T ∧ q ∈ T then 1 else 0 := by
  simp only [← erase_iff hpq, Matrix.mul_apply]
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ T <;> simp [bitMinus,bitPlus,hp,hq]

private lemma minus_plus (hpq : p ≠ q) (S T : Finset ι) :
    (bitMinus p * bitPlus q) S T =
      if S \ {p,q} = T \ {p,q} ∧ p ∉ S ∧ q ∈ S ∧ p ∈ T ∧ q ∉ T then 1 else 0 := by
  simp only [← insert_iff hpq, Matrix.mul_apply]
  by_cases hp : p ∈ S
  · simp [lower_entry,hp]
  simp only [lower_entry, hp, not_false_eq_true, true_and, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq']
  rw [← conjTranspose_conjTranspose (bitPlus q), conjTranspose_apply]
  change star (bitMinus q T (insert p S)) = _
  rw [lower_entry]
  simp [eq_comm]

omit [Fintype ι] in
private lemma pair_eq :
    pairBits p q S = pairBits p q T ↔ (p ∈ S ↔ p ∈ T) ∧ (q ∈ S ↔ q ∈ T) := by
  have h (X : Finset ι) (b : Bool) : b ∈ pairBits p q X ↔ pairIndex p q b ∈ X := by
    rw [pairBits, Finset.mem_filter]
    simp
  simp [Finset.ext_iff, Bool.forall_bool, h, pairIndex]

omit [Fintype ι] in
private lemma pair_one :
    (pairBits p q S).card = 1 ↔ (p ∈ S ∧ q ∉ S) ∨ (p ∉ S ∧ q ∈ S) := by
  rw [pairBits, Finset.card_filter, Fintype.sum_bool]
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [pairIndex,hp,hq]

omit [Fintype ι] in
private lemma all_eq :
    S = T ↔ S \ {p,q} = T \ {p,q} ∧ (p ∈ S ↔ p ∈ T) ∧ (q ∈ S ↔ q ∈ T) := by
  rw [away_iff]
  constructor
  · rintro rfl; simp
  · rintro ⟨h,hp,hq⟩
    ext k
    by_cases h₁ : k = p
    · exact h₁.symm ▸ hp
    by_cases h₂ : k = q
    · exact h₂.symm ▸ hq
    exact h k h₁ h₂

set_option maxHeartbeats 1000000 in
theorem embedPair_exchange (hpq : p ≠ q) :
    embedPair p q hPair = bitZ p * bitZ q -
      (1/2:ℂ) • (bitPlus p * bitMinus q + bitMinus p * bitPlus q) := by
  ext S T
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, plus_minus hpq, minus_plus hpq,
    bitZ, bitZ, diagonal_mul_diagonal, diagonal_apply]
  simp only [all_eq (p := p) (q := q) (S := S) (T := T)]
  by_cases ho : S \ {p,q} = T \ {p,q}
  · by_cases h₁ : p ∈ S <;> by_cases h₂ : q ∈ S <;>
      by_cases h₃ : p ∈ T <;> by_cases h₄ : q ∈ T <;>
      norm_num [embedPair, hPair, singlet, Matrix.one_apply, pair_eq, pair_one,
        ho,h₁,h₂,h₃,h₄]
  · simp [embedPair,ho]

end Haldane.Model.Minor
