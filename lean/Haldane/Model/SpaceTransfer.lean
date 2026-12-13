import Haldane.Model.Multiplet
import Haldane.Model.SpaceComparison
import Haldane.Model.CheckerTrace
import Haldane.Model.SpatialPair

/-!
# Multiplicity in the finite checkerboard

The symmetric transfer and the pair of alternating layers have the same
power traces. Its eigenvalues in descending order agree at indices 1, 2
and 3, counting from 0. The top need not be proved simple for this step.
-/
noncomputable section
namespace Haldane.Model
open Matrix
open scoped MatrixOrder ComplexOrder

theorem spatial_transfer_triple {L : ℕ} (hL : 2 ≤ L) (he : Even L) {τ : ℝ} (ht : 0 < τ)
    (hA : (spatialLayer L τ false).PosDef) (hB : (spatialLayer L τ true).PosDef)
    (i j k : Fin (Fintype.card (Slice L))) (hi : i.val = 1) (hj : j.val = 2) (hk : k.val = 3) :
    let e := (Minor.transfer_pos hA hB).isHermitian.eigenvalues₀
    e i = e j ∧ e j = e k := by
  have ⟨haz, hap⟩ := spatialLayer_spin hL he τ false
  have ⟨hbz, hbp⟩ := spatialLayer_spin hL he τ true
  have hz := spinTransfer_commute hA haz hbz
  have hp := spinTransfer_commute hA hap hbp
  have hx := space_neutral_witness hL he hA hB
    (spatialLayer_preserves he ht false) (spatialLayer_preserves he ht true) hz haz hap
    (spatial_perron hL he ht hA hB).2
  have h := multiplet_triple hL (spinTransfer_hermitian hA hB) hz hp hx
    (spatial_neutral_comparison hL he ht hA hB) i j k hi hj hk
  have hr : (spinTransfer_hermitian hA hB).eigenvalues₀ =
      (Minor.transfer_pos hA hB).isHermitian.eigenvalues₀ :=
    Minor.complex_eigenvalues _
  rw [hr] at h
  exact h

/-- At every positive depth the same ranked list works for every even length.
The temporal circumference is twice the depth, including at depth one. -/
theorem checkerboard_ranks (t : ℝ) (ht : 0 < t) (p : ℕ) :
    ∃ r, Ranked (fun n => timeTrace n (p+1) t) r ∧ TripleRank r := by
  let τ := t / (↑(p+1 : ℕ) : ℝ)
  have hτ : 0 < τ := div_pos ht (by positivity)
  have hL : 2 ≤ 2*(p+1) := by omega
  have he := even_two_mul (p+1)
  have hA := spatialLayer_pos he hτ false
  have hB := spatialLayer_pos he hτ true
  refine real_ranked_pair hA.posSemidef hB.posSemidef ?_
    (spatial_transfer_triple hL he hτ hA hB) ?_
  · intro m hm
    exact checkerboard_trace (timeGate τ) hm (Nat.succ_pos p)
  · rw [card_config]
    exact le_trans (by decide : 4 ≤ (5:ℕ)^2) (Nat.pow_le_pow_right (by decide) hL)

end Haldane.Model
