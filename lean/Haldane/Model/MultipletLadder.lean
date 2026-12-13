import Haldane.Model.MultipletSector

/-!
# Spin ladders for a commuting transfer

The same descent argument applies to each sign of the charge. At weight
one the ladder also crosses zero. Indeed the two squared norms agree at
zero and the adjoint cannot annihilate a nonzero vector in the image.
-/

namespace Haldane.Model
open Matrix
open scoped ComplexOrder

namespace Multiplet

variable {L : ℕ} {T Z A : SliceMat L}

structure Ladder (T Z A : SliceMat L) : Prop where
  comm : Commute T Aᴴ
  shift : Z * Aᴴ - Aᴴ * Z = -Aᴴ
  diff : A * Aᴴ - Aᴴ * A = (2 : ℂ) • Z

theorem down (hT : T.IsHermitian) (hp : Commute T (signedPlus L)) :
    Ladder T (axial L) (signedPlus L) := by
  refine ⟨?_, (signed_comm L).2.1, (signed_comm L).2.2⟩
  have h : Commute Tᴴ (signedPlus L)ᴴ := hp.star_star
  rwa [hT.eq] at h

theorem up (hp : Commute T (signedPlus L)) :
    Ladder T (-axial L) (signedPlus L)ᴴ := by
  constructor
  · rwa [conjTranspose_conjTranspose]
  · rw [conjTranspose_conjTranspose, neg_mul, mul_neg, ← neg_sub', (signed_comm L).1]
  · rw [conjTranspose_conjTranspose, smul_neg, ← (signed_comm L).2.2, neg_sub]

variable {e : ℝ} {u : Slice L → ℂ} {m : ℤ}

theorem Ladder.same (h : Ladder T Z A) (he : T *ᵥ u = (e : ℂ) • u) :
    T *ᵥ (Aᴴ *ᵥ u) = (e : ℂ) • (Aᴴ *ᵥ u) := by
  rw [mulVec_mulVec, h.comm.eq, ← mulVec_mulVec, he, mulVec_smul]

theorem Ladder.step (h : Ladder T Z A) (hZ : Z *ᵥ u = (m:ℂ) • u) :
    Z *ᵥ (Aᴴ *ᵥ u) = ((m-1:ℤ):ℂ) • (Aᴴ *ᵥ u) := by
  rw [mulVec_mulVec, sub_eq_iff_eq_add.mp h.shift, add_mulVec, neg_mulVec, ← mulVec_mulVec,
    hZ, mulVec_smul, Int.cast_sub, Int.cast_one, sub_smul, one_smul, sub_eq_add_neg, add_comm]

/-- Descend from any strictly positive integer charge to charge one. -/
theorem Ladder.descend (h : Ladder T Z A) {m : ℤ} {u : Slice L → ℂ}
    (hm : 0 < m) (hu : u ≠ 0)
    (he : T *ᵥ u = (e:ℂ) • u) (hZ : Z *ᵥ u = (m:ℂ) • u) :
    ∃ v : Slice L → ℂ, v ≠ 0 ∧ T *ᵥ v = (e:ℂ) • v ∧ Z *ᵥ v = v := by
  by_cases h1 : m = 1
  · exact ⟨u, hu, he, by simpa [h1] using hZ⟩
  exact h.descend (m := m-1) (by omega) ((Bounds.ladder_nonzero h.diff hu hZ).1 hm)
    (h.same he) (h.step hZ)
termination_by m.toNat
decreasing_by omega

/-- Starting at weight one, the next two vectors are nonzero and
have distinct weights zero and minus one. -/
theorem Ladder.cross (h : Ladder T Z A) (hu : u ≠ 0) (he : T *ᵥ u = (e:ℂ) • u)
    (hZ : Z *ᵥ u = u) :
    let v := Aᴴ *ᵥ u
    let w := Aᴴ *ᵥ v
    v ≠ 0 ∧ w ≠ 0 ∧ T *ᵥ v = (e:ℂ) • v ∧ T *ᵥ w = (e:ℂ) • w ∧
      Z *ᵥ v = 0 ∧ Z *ᵥ w = -w := by
  let v := Aᴴ *ᵥ u
  let w := Aᴴ *ᵥ v
  have h1 : Z *ᵥ u = ((1:ℤ):ℂ) • u := by simpa using hZ
  have hv : v ≠ 0 := (Bounds.ladder_nonzero h.diff hu h1).1 one_pos
  have hzv : Z *ᵥ v = 0 := by simpa [v] using h.step h1
  have hzw : Z *ᵥ w = -w := by
    have h0 : Z *ᵥ v = ((0:ℤ):ℂ) • v := by simpa using hzv
    simpa [w] using h.step h0
  refine ⟨hv, ?_, h.same he, h.same (h.same he), hzv, hzw⟩
  intro hw
  have hx := congrArg (fun M : SliceMat L => M *ᵥ v) h.diff
  change Aᴴ *ᵥ v = 0 at hw
  simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec, hw, hzv,
    mulVec_zero, smul_zero, zero_sub, neg_eq_zero] at hx
  have ha : A *ᵥ v = 0 := by
    rw [← conjTranspose_mul_self_mulVec_eq_zero, ← mulVec_mulVec]
    exact hx
  apply hv
  unfold v
  rw [← conjTranspose_mul_self_mulVec_eq_zero, conjTranspose_conjTranspose, ← mulVec_mulVec]
  exact ha

theorem weight_one (hL : 2 ≤ L) : ((oneCharge L hL).val : ℤ) - 2*L = 1 := by
  unfold oneCharge
  dsimp only
  omega

theorem weight_rev (hL : 2 ≤ L) : ((oneCharge L hL).rev.val : ℤ) - 2*L = -1 := by
  have := Fin.rev_add_cast (oneCharge L hL)
  have := weight_one hL
  omega

theorem one_attained (hL : 2 ≤ L) (hT : T.IsHermitian) (hz : Commute T (axial L)) :
    ∃ u : Slice L → ℂ, u ≠ 0 ∧ T *ᵥ u = (sectorMax hT (oneCharge L hL):ℂ) • u ∧
      axial L *ᵥ u = u := by
  simpa only [weight_one hL, Int.cast_one, one_smul] using max_attained hT hz (oneCharge L hL)

theorem le_one (hL : 2 ≤ L) (hT : T.IsHermitian) (hz : Commute T (axial L))
    (hu : u ≠ 0) (he : T *ᵥ u = (e:ℂ) • u) (huZ : axial L *ᵥ u = u) :
    e ≤ sectorMax hT (oneCharge L hL) := by
  apply le_max hT hz _ hu he
  rw [weight_one hL, Int.cast_one, one_smul, huZ]

theorem le_rev (hL : 2 ≤ L) (hT : T.IsHermitian) (hz : Commute T (axial L))
    (hu : u ≠ 0) (he : T *ᵥ u = (e:ℂ) • u) (huZ : axial L *ᵥ u = -u) :
    e ≤ sectorMax hT (oneCharge L hL).rev := by
  apply le_max hT hz _ hu he
  rw [weight_rev hL, Int.cast_neg, Int.cast_one, neg_smul, one_smul, huZ]

end Multiplet

open Multiplet

/-- The sectors with weights plus and minus one have equal largest eigenvalues. -/
theorem multiplet_rev {L : ℕ} (hL : 2 ≤ L) {T : SliceMat L}
    (hT : T.IsHermitian) (hz : Commute T (axial L)) (hp : Commute T (signedPlus L)) :
    sectorMax hT (oneCharge L hL).rev = sectorMax hT (oneCharge L hL) := by
  apply le_antisymm
  · obtain ⟨u,hu,he,hZ⟩ := max_attained hT hz (oneCharge L hL).rev
    rw [weight_rev hL, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at hZ
    have huZ : (-axial L) *ᵥ u = u := by rw [neg_mulVec, hZ, neg_neg]
    obtain ⟨_,hw,_,hwT,_,hwZ⟩ := (up hp).cross hu he huZ
    exact le_one hL hT hz hw hwT (by simpa only [neg_mulVec, neg_inj] using hwZ)
  · obtain ⟨u,hu,he,hZ⟩ := one_attained hL hT hz
    obtain ⟨_,hw,_,hwT,_,hwZ⟩ := (down hT hp).cross hu he hZ
    exact le_rev hL hT hz hw hwT hwZ

end Haldane.Model
