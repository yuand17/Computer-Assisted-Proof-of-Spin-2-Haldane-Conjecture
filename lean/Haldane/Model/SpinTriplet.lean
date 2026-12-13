import Haldane.Model.SpinSymmetry
import Haldane.Model.SpinThree
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Three eigenvectors from a charge-one eigenvector

Lowering a nonzero vector of magnetic weight one cannot give zero.
The next step, at weight zero, is more delicate. If it vanished, the
commutator would force the raised zero-weight vector to vanish as well,
contradicting the same positivity calculation at weight one. No
irreducible-representation classification is needed.
-/

namespace Haldane.Model
open Matrix
open scoped ComplexOrder

variable {L : ℕ}

private theorem raised_lowering_ne_zero (v : (Fin L → Fin 5) → ℂ) (hv : v ≠ 0)
    (hZ : totalSpin L 2 *ᵥ v = v) :
    totalRaising L *ᵥ totalLowering L *ᵥ v ≠ 0 := by
  intro he
  have hr := congrArg (fun A : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ => A *ᵥ v) (comm_rl L)
  simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec, hZ, he, zero_sub] at hr
  have hpos := (posSemidef_conjTranspose_mul_self (totalRaising L)).dotProduct_mulVec_nonneg v
  rw [raising_adjoint, ← mulVec_mulVec, neg_eq_iff_eq_neg.mp hr, dotProduct_neg, dotProduct_smul,
    two_smul] at hpos
  have hvpos := dotProduct_star_self_pos_iff.mpr hv
  exact (not_lt_of_ge hpos) (neg_neg_of_pos (add_pos hvpos hvpos))

/-- A fixed energy with a nonzero charge-one eigenvector has full-space
multiplicity at least three, even if further eigenstates tie at this energy. -/
theorem triplet_finrank (hL : 2 ≤ L) {e : ℝ} (v : (Fin L → Fin 5) → ℂ) (hv : v ≠ 0)
    (hH : (model.hamiltonian L) *ᵥ v = (e : ℂ) • v) (hZ : totalSpin L 2 *ᵥ v = v) :
    3 ≤ Module.finrank ℂ (Module.End.eigenspace ((model.hamiltonian L).toEuclideanLin)
      (e : ℂ)) := by
  let u := totalLowering L *ᵥ v
  let w := totalLowering L *ᵥ u
  have hr : totalRaising L *ᵥ u ≠ 0 := raised_lowering_ne_zero v hv hZ
  have hu : u ≠ 0 := by
    intro he
    exact hr (he.symm ▸ mulVec_zero (totalRaising L))
  have lower (x : (Fin L → Fin 5) → ℂ) :
      totalSpin L 2 *ᵥ totalLowering L *ᵥ x =
      totalLowering L *ᵥ (totalSpin L 2 *ᵥ x) - (totalLowering L *ᵥ x) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec]
    congr 1
    exact (sub_eq_iff_eq_add.mp (comm_zl L)).trans (by abel)
  have hzu : totalSpin L 2 *ᵥ u = 0 := by
    unfold u
    rw [lower, hZ, sub_self]
  have hzw : totalSpin L 2 *ᵥ w = -w := by
    unfold w
    rw [lower, hzu, mulVec_zero, zero_sub]
  have hw : w ≠ 0 := by
    intro he
    change totalLowering L *ᵥ u = 0 at he
    have h := congrArg (fun A : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ => A *ᵥ u) (comm_rl L)
    simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec, hzu, he, mulVec_zero,
      smul_zero, zero_sub, neg_eq_zero] at h
    apply hr
    rw [← conjTranspose_mul_self_mulVec_eq_zero, raising_adjoint, ← mulVec_mulVec]
    exact h
  have same (x : (Fin L → Fin 5) → ℂ) (hx : model.hamiltonian L *ᵥ x = (e : ℂ) • x) :
      model.hamiltonian L *ᵥ totalLowering L *ᵥ x = (e : ℂ) • (totalLowering L *ᵥ x) := by
    rw [mulVec_mulVec, ← (commutes_lowering hL).eq, ← mulVec_mulVec, hx, mulVec_smul]
  exact three_finrank _ (totalSpin L 2) v u w hv hu hw hH (same v hH) (same u (same v hH))
    hZ hzu hzw

end Haldane.Model
