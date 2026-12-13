import Haldane.Model.SpacePerronPath
import Haldane.Model.MinorPerron

/-! The top eigenvector of a symmetric spatial transfer on a fixed
occupation sector has a strictly positive image under the square root
of the first layer, after choosing its sign. -/

noncomputable section
namespace Haldane.Model
open Matrix Minor
open scoped MatrixOrder

variable {L : ℕ} {τ : ℝ}

theorem spatialLayer_preserves (he : Even L) (ht : 0 < τ) (b : Bool) :
    PreservesCharge (spatialLayer L τ b) :=
  spaceLayer_off he (turnGate_nonneg ht) (turnGate_pos_iff ht) b

theorem spatialLayer_nonneg (ht : 0 < τ) (b : Bool) (σ ν : Slice L) :
    0 ≤ spatialLayer L τ b σ ν :=
  spaceLayer_nonneg (turnGate_nonneg ht) b σ ν

theorem spatial_perron_sector (hL : 2 ≤ L) (he : Even L) (ht : 0 < τ)
    (hA : (spatialLayer L τ false).PosDef) (hB : (spatialLayer L τ true).PosDef)
    (q : Fin (4*L+1)) :
    let A := spatialLayer L τ false
    let B := spatialLayer L τ true
    (∀ v : Sector L q → ℝ, v ≠ 0 → spaceSector A B q *ᵥ v = spaceTop hA hB q • v →
      ∀ i, (CFC.sqrt (spaceBlock A q) *ᵥ v) i ≠ 0) ∧
    ∃ v : Sector L q → ℝ, v ≠ 0 ∧ spaceSector A B q *ᵥ v = spaceTop hA hB q • v ∧
      ∀ i, 0 < (CFC.sqrt (spaceBlock A q) *ᵥ v) i := by
  let A := spatialLayer L τ false
  let B := spatialLayer L τ true
  have ha : (spaceBlock A q).PosDef := hA.submatrix Subtype.val_injective
  have hb : (spaceBlock B q).PosDef := hB.submatrix Subtype.val_injective
  have ha' (i j) : 0 ≤ spaceBlock A q i j := spatialLayer_nonneg ht false i.val j.val
  have hb' (i j) : 0 ≤ spaceBlock B q i j := spatialLayer_nonneg ht true i.val j.val
  have hc := spaceLayer_connected hL he (turnGate_nonneg ht) (turnGate_pos_iff ht) q
  let H := (spaceSector_pos hA hB q).isHermitian
  have hmax (i) : H.eigenvalues i ≤ spaceTop hA hB q := by
    unfold IsHermitian.eigenvalues spaceTop
    apply H.eigenvalues₀_antitone
    exact Nat.zero_le _
  refine ⟨transfer_perron ha hb ha' hb' hc hmax, ?_⟩
  let j := firstRank q
  let v := fun i => orth H i j
  have hv : v ≠ 0 := by
    intro hz
    have hh (i) : orth H i j = 0 := congrFun hz i
    have hj := congrArg (fun U => U j j) (orth_left H)
    simp [Matrix.mul_apply, hh] at hj
  exact transfer_positive ha hb ha' hb' hc hmax v hv (orth_eigenvector H j)

theorem spatial_perron (hL : 2 ≤ L) (he : Even L) (ht : 0 < τ)
    (hA : (spatialLayer L τ false).PosDef) (hB : (spatialLayer L τ true).PosDef) :
    let A := spatialLayer L τ false
    let B := spatialLayer L τ true
    let q := zeroCharge L
    (∀ v : Sector L q → ℝ, v ≠ 0 → spaceSector A B q *ᵥ v = spaceTop hA hB q • v →
      ∀ i, (CFC.sqrt (spaceBlock A q) *ᵥ v) i ≠ 0) ∧
    ∃ v : Sector L q → ℝ, v ≠ 0 ∧ spaceSector A B q *ᵥ v = spaceTop hA hB q • v ∧
      ∀ i, 0 < (CFC.sqrt (spaceBlock A q) *ᵥ v) i :=
  spatial_perron_sector hL he ht hA hB (zeroCharge L)

end Haldane.Model
