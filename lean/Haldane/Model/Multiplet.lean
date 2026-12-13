import Haldane.Model.MultipletLadder
import Haldane.Model.SpinTopRank
import Haldane.Model.SpinThree

/-!
# First three ranks after the leading spatial weight

A transfer eigenvector with a charged component descends to a state at
weight one or minus one. Above the common sector maximum only neutral
eigenvectors remain. A comparison within the neutral block bounds this
space by one dimension. In case of equality at the head, a neutral vector
outside the image of lowering supplies a fourth independent vector.
-/

namespace Haldane.Model
open Matrix WithLp
open Multiplet

namespace Multiplet
variable {L : ℕ} {T : SliceMat L} {e f : ℝ}

/-- Every eigenvector strictly above the charged maximum is neutral,
including a vector initially given as a sum of several weight components. -/
theorem neutral_above (hL : 2 ≤ L) (hT : T.IsHermitian) (hz : Commute T (axial L))
    (hp : Commute T (signedPlus L)) (he : sectorMax hT (oneCharge L hL) < e)
    {v : Slice L → ℂ} (hev : T *ᵥ v = (e:ℂ) • v) :
    ∀ σ, occupation σ ≠ zeroCharge L → v σ = 0 := by
  intro σ hσ
  by_contra hv
  let q := occupation σ
  let x : Sector L q → ℂ := fun i => v i.val
  have hx : x ≠ 0 := fun h => hv (congrFun h ⟨σ,rfl⟩)
  have hxT : sectorOp T q *ᵥ x = (e:ℂ) • x := restrict_eigen hz hev
  have hxZ := extend_weight x
  have hq : (q.val:ℤ) - 2*L ≠ 0 := by
    intro h
    apply hσ
    apply Fin.ext
    change q.val = 2*L
    omega
  apply he.not_ge
  rcases lt_or_gt_of_ne hq with hm | hm
  · have hZ : (-axial L) *ᵥ extendSector x =
        ((-((q.val:ℤ)-2*L):ℤ):ℂ) • extendSector x := by
      rw [neg_mulVec, hxZ, Int.cast_neg, neg_smul]
    obtain ⟨w,hw,hwT,hwZ⟩ := (up hp).descend (neg_pos.mpr hm) (extend_ne hx) (extend_eigen hz hxT) hZ
    rw [← multiplet_rev hL hT hz hp]
    rw [neg_mulVec] at hwZ
    exact le_rev hL hT hz hw hwT (neg_eq_iff_eq_neg.mp hwZ)
  · obtain ⟨w,hw,hwT,hwZ⟩ := (down hT hp).descend hm (extend_ne hx) (extend_eigen hz hxT) hxZ
    exact le_one hL hT hz hw hwT hwZ

/-- All eigenvectors above the cutoff span one line when only the
first entry of the descending list is allowed to exceed the cutoff. -/
private theorem first_only {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {c : ℝ}
    (hb : ∀ i : Fin (Fintype.card ι), 0 < i.val → hM.eigenvalues₀ i ≤ c)
    (he : c < e) (hf : c < f) {v w : ι → ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hev : M *ᵥ v = (e:ℂ) • v) (hfw : M *ᵥ w = (f:ℂ) • w) :
    ∃ z : ℂ, w = z • v := by
  let s := Finset.univ.filter (fun i : Fin (Fintype.card ι) => hM.eigenvalues₀ i = e)
  have unique (i j : Fin (Fintype.card ι)) (hi : c < hM.eigenvalues₀ i)
      (hj : c < hM.eigenvalues₀ j) : i = j := by
    have h0 : ¬ 0 < i.val := fun h => hi.not_ge (hb i h)
    have h1 : ¬ 0 < j.val := fun h => hj.not_ge (hb j h)
    omega
  have hef : e = f := by
    obtain ⟨i,hi⟩ := eigen_index hM hv hev
    obtain ⟨j,hj⟩ := eigen_index hM hw hfw
    unfold IsHermitian.eigenvalues at hi hj
    exact hi.symm.trans ((congrArg _ (unique _ _ (he.trans_eq hi.symm) (hf.trans_eq hj.symm))).trans hj)
  subst f
  let V := Module.End.eigenspace M.toEuclideanLin (e:ℂ)
  let x : V := ⟨toLp 2 v, Module.End.mem_eigenspace_iff.mpr (congrArg (toLp 2) hev)⟩
  let y : V := ⟨toLp 2 w, Module.End.mem_eigenspace_iff.mpr (congrArg (toLp 2) hfw)⟩
  have hx : x ≠ 0 := fun h => hv ((toLp_eq_zero 2).mp (congrArg Subtype.val h))
  have hcard : s.card = Module.finrank ℂ V := by
    have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    unfold V
    rw [← h.card_filter_eigenvalues_eq finrank_euclideanSpace]
    refine Finset.card_equiv (Equiv.refl _) fun i ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.refl_apply]
    exact Complex.ofReal_inj.symm
  have hdim : Module.finrank ℂ V = 1 := by
    have hlo : 0 < Module.finrank ℂ V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,hx⟩
    have hhi : s.card ≤ 1 := Finset.card_le_one_iff.mpr fun {i j} hi hj =>
      unique i j (he.trans_eq (Finset.mem_filter.mp hi).2.symm)
        (he.trans_eq (Finset.mem_filter.mp hj).2.symm)
    omega
  obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hdim y
  exact ⟨z, (toLp_injective 2) (congrArg Subtype.val hz.symm)⟩

theorem proportional_above (hL : 2 ≤ L) (hT : T.IsHermitian) (hz : Commute T (axial L))
    (hp : Commute T (signedPlus L))
    (hcomp : ∀ i : Fin (Fintype.card (Sector L (zeroCharge L))), 0 < i.val →
      (hT.submatrix (Subtype.val : Sector L (zeroCharge L) → Slice L)).eigenvalues₀ i ≤
        sectorMax hT (oneCharge L hL))
    (he : sectorMax hT (oneCharge L hL) < e) (hf : sectorMax hT (oneCharge L hL) < f)
    (v w : Slice L → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hev : T *ᵥ v = (e:ℂ) • v) (hfw : T *ᵥ w = (f:ℂ) • w) :
    ∃ z : ℂ, w = z • v := by
  have hv0 := neutral_above hL hT hz hp he hev
  have hw0 := neutral_above hL hT hz hp hf hfw
  obtain ⟨z,hz'⟩ := first_only _ hcomp he hf (restrict_ne hv hv0) (restrict_ne hw hw0)
    (restrict_eigen hz hev) (restrict_eigen hz hfw)
  refine ⟨z, ?_⟩
  funext σ
  by_cases hσ : occupation σ = zeroCharge L
  · exact congrFun hz' ⟨σ,hσ⟩
  · simp [hv0 σ hσ, hw0 σ hσ]

end Multiplet

/-- With a neutral upper comparison and a neutral top vector outside the
image of lowering, the second to fourth transfer eigenvalues coincide. -/
theorem multiplet_triple {L : ℕ} (hL : 2 ≤ L) {T : SliceMat L}
    (hT : T.IsHermitian) (hz : Commute T (axial L)) (hp : Commute T (signedPlus L))
    (hx : ∃ x : Slice L → ℂ, x ≠ 0 ∧ T *ᵥ x = (sectorMax hT (zeroCharge L) : ℂ) • x ∧
      axial L *ᵥ x = 0 ∧ ¬ ∃ w, x = (signedPlus L)ᴴ *ᵥ w)
    (hcomp : ∀ i : Fin (Fintype.card (Sector L (zeroCharge L))), 0 < i.val →
      (hT.submatrix (Subtype.val : Sector L (zeroCharge L) → Slice L)).eigenvalues₀ i ≤
        sectorMax hT (oneCharge L hL))
    (i j k : Fin (Fintype.card (Slice L))) (hi : i.val = 1) (hj : j.val = 2) (hk : k.val = 3) :
    hT.eigenvalues₀ i = hT.eigenvalues₀ j ∧ hT.eigenvalues₀ j = hT.eigenvalues₀ k := by
  refine top_rank hT (sectorMax hT (oneCharge L hL))
    (fun _ _ => proportional_above hL hT hz hp hcomp) ?_ i j k hi hj hk
  obtain ⟨u,hu,huT,huZ⟩ := one_attained hL hT hz
  obtain ⟨hv,hw,hvT,hwT,hvZ,hwZ⟩ := (down hT hp).cross hu huT huZ
  obtain ⟨x,hx,hxT,hxZ,hout⟩ := hx
  have hle : sectorMax hT (oneCharge L hL) ≤ sectorMax hT (zeroCharge L) := by
    apply le_max hT hz _ hv hvT
    simpa [zeroCharge] using hvZ
  rcases hle.eq_or_lt with he | hlt
  · right
    rw [← he] at hxT
    refine four_finrank T (axial L) _ _ _ x hu hv hw ?_ huT hvT hwT hxT huZ hvZ hwZ hxZ
    rintro ⟨c,hc⟩
    exact hout ⟨c • u, by rw [mulVec_smul, hc]⟩
  · left
    obtain ⟨a,ha⟩ := eigen_index hT hx hxT
    exact ⟨⟨a, hlt.trans_eq ha.symm⟩,
      three_finrank T (axial L) _ _ _ hu hv hw huT hvT hwT huZ hvZ hwZ⟩

end Haldane.Model
