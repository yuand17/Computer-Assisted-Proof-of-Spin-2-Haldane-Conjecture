import Haldane.Model.SpaceVectors
import Haldane.Model.SpaceSpin
import Haldane.Model.SpacePerron
import Haldane.Model.SpaceMinor
import Haldane.Model.MultipletLadder
import Haldane.Model.TurnProof
import Haldane.Model.StableLayers

/-!
# The charged level bounds the neutral excitations of the transfer

Use the real positive layers for the minor argument, then apply spin
reversal through the two signed ladder operations. The off-axis
eigenvalues bound all but the first entry in the neutral block.
-/
noncomputable section
namespace Haldane.Model
open Matrix Haldane.Stable Minor
open scoped MatrixOrder ComplexOrder

variable {L : ℕ} {τ : ℝ}

theorem spatialLayer_pos (he : Even L) (ht : 0 < τ) (b : Bool) :
    (spatialLayer L τ b).PosDef :=
  spaceLayer_posDef he (turnGate_posDef ht) b

theorem spatialLayer_stable (he : Even L) (ht : 0 < τ) (r : ℕ) :
    let A := spatialLayer L τ false
    let B := spatialLayer L τ true
    IsStable (V L * (((A*B)^r*A).map Complex.ofReal) * (V L)ᴴ) := by
  let A := spatialLayer L τ false
  let B := spatialLayer L τ true
  change IsStable (V L * (((A*B)^r*A).map Complex.ofRealHom) * (V L)ᴴ)
  rw [Matrix.map_mul, Matrix.map_pow, Matrix.map_mul]
  change IsStable (V L * (((A.map Complex.ofReal) * (B.map Complex.ofReal))^r *
    (A.map Complex.ofReal)) * (V L)ᴴ)
  unfold A B
  rw [spatialLayer_cast, spatialLayer_cast]
  exact stable_space_power he (turnGate_stable ht) r

theorem spatial_neutral_comparison (hL : 2 ≤ L) (he : Even L) (ht : 0 < τ)
    (hA : (spatialLayer L τ false).PosDef) (hB : (spatialLayer L τ true).PosDef)
    (j : Fin (Fintype.card (Sector L (zeroCharge L)))) (hj : 0 < j.val) :
    ((spinTransfer_hermitian hA hB).submatrix
      (Subtype.val : Sector L (zeroCharge L) → Slice L)).eigenvalues₀ j ≤
        sectorMax (spinTransfer_hermitian hA hB) (oneCharge L hL) := by
  have ha := spatialLayer_preserves he ht false
  have hb := spatialLayer_preserves he ht true
  have h₁ := spatialLayer_spin hL he τ false
  have h₂ := spatialLayer_spin hL he τ true
  have hrev := multiplet_rev hL (spinTransfer_hermitian hA hB)
    (spinTransfer_commute hA h₁.1 h₂.1) (spinTransfer_commute hA h₁.2 h₂.2)
  rw [spaceSector_max hA hB ha hb, spaceSector_max hA hB ha hb] at hrev
  have hsq := space_minor_bound hL hA hB ha hb (spatialLayer_stable he ht)
    (spatial_perron hL he ht hA hB).1 j hj
  rw [hrev, ← sq] at hsq
  rw [spaceSector_ranks hA hB ha hb, spaceSector_max hA hB ha hb]
  exact le_of_sq_le_sq hsq (spaceTop_pos hA hB _).le

end Haldane.Model
