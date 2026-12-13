import Haldane.Model.SpaceSetup
import Haldane.Model.SpinLayerBase
import Haldane.Model.SpinRotate
import Haldane.Model.SpinSymmetry

/-!
# Spin commutation on the full spatial layer

Conjugating a single raising operator by the Marshall sign changes its
sign exactly on the odd sublattice. Grouping sites as (i,i−1) gives
the sum of the commuting two-site generators, including the pair that
crosses the periodic boundary.
-/
noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps Haldane.Stable

variable {L : ℕ}

theorem spatialLayer_cast (L : ℕ) (τ : ℝ) (b : Bool) :
    (spatialLayer L τ b).map Complex.ofReal =
      spaceLayer ((turnGate (timeGate τ)).map Complex.ofReal) L b := by
  ext x y : 1
  simp only [spatialLayer, spaceLayer, Matrix.map_apply, Matrix.of_apply, Complex.ofReal_prod]

private def phase (b : Bool) : ℂ := if b then -1 else 1

private theorem phase_neg (b : Bool) : phase (!b) = -phase b := by
  cases b <;> simp [phase]

private theorem sign_change_raise (i : Fin L) (x y : Slice L)
    (h : ∀ k, k ≠ i → x k = y k) (hi : (x i).val = (y i).val + 1) :
    (subSign x : ℂ) * (subSign y : ℂ) = phase (decide (Odd i.val)) := by
  have hs (n : ℕ) : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← Complex.ofReal_mul, subSign, subSign, ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_one (s := Finset.univ.erase i) ?_]
  · by_cases ho : Odd i.val
    · rw [ite_eq_left ho, ite_eq_left ho, hi, mul_one, pow_succ, mul_right_comm, hs]
      simp [phase, ho]
    · simp [phase, ho]
  · intro j hj
    rw [h j (Finset.mem_erase.mp hj).1]
    split
    · exact hs _
    · exact one_mul _

private theorem signed_site_raise (i : Fin L) :
    signMatrix L * siteOp i raising * signMatrix L =
      phase (decide (Odd i.val)) • siteOp i raising := by
  ext x y : 1
  rw [signMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, siteOp_apply, mul_right_comm]
  split
  · next h =>
    by_cases hi : (x i).val = (y i).val + 1
    · rw [sign_change_raise i x y h hi]
    · rw [raising_zero hi, mul_zero, mul_zero]
  · rw [mul_zero, mul_zero]

private theorem site_one (i : Fin L) : siteOp i (1 : Matrix (Fin 5) (Fin 5) ℂ) = 1 := by
  simpa only [siteOp, ite_self] using (piTensor_one (ι := Fin L) (n := Fin 5) (R := ℂ))

private theorem sum_pairs (he : Even L) (b : Bool) (f : Fin L → SliceMat L) :
    ∑ i, f i = ∑ i : LayerIndex L b, (f i.val + f ((finRotate L).symm i.val)) := by
  rw [← (layerEquiv he b).sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, layerEquiv_zero, layerEquiv_one]

private theorem prev_ne (hL : 2 ≤ L) (i : Fin L) : i ≠ (finRotate L).symm i := by
  have h := ne_finRotate hL ((finRotate L).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private theorem axial_pairs (hL : 2 ≤ L) (he : Even L) (b : Bool) :
    axial L = ∑ i : LayerIndex L b, bondOp i.val ((finRotate L).symm i.val) pairZC := by
  rw [axial, ← Bounds.total_magnetic_diagonal, siteSum, sum_pairs he b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairZC, bondOp_add, site_bond (prev_ne hL _), site_bond (prev_ne hL _),
    site_one, site_one, Matrix.mul_one, Matrix.one_mul]

private theorem signedPlus_pairs (hL : 2 ≤ L) (he : Even L) (b : Bool) :
    signedPlus L = ∑ i : LayerIndex L b,
      phase b • bondOp i.val ((finRotate L).symm i.val) pairRaisingC := by
  rw [signedPlus, siteSum, Finset.mul_sum, Finset.sum_mul, sum_pairs he b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairRaisingC, bondOp_sub, site_bond (prev_ne hL _), site_bond (prev_ne hL _),
    site_one, site_one, Matrix.mul_one, Matrix.one_mul, signed_site_raise,
    signed_site_raise, parity_prev he, i.property, phase_neg, neg_smul, smul_sub, sub_eq_add_neg]

/-- Each layer commutes with both generators. Each ordered pair
carries opposite raising signs, with one overall sign fixed by the layer. -/
theorem spatialLayer_spin {L : ℕ} (hL : 2 ≤ L) (he : Even L) (τ : ℝ) (b : Bool) :
    Commute ((spatialLayer L τ b).map Complex.ofReal) (axial L) ∧
      Commute ((spatialLayer L τ b).map Complex.ofReal) (signedPlus L) := by
  rw [spatialLayer_cast, axial_pairs hL he b, signedPlus_pairs hL he b]
  constructor
  · exact Commute.sum_right _ _ _ fun i _ =>
      (commute_bond_spaceLayer hL he i (turnGate_commute_zC τ)).symm
  · exact Commute.sum_right _ _ _ fun i _ =>
      (commute_bond_spaceLayer hL he i (turnGate_commute_raisingC τ)).symm.smul_right _

end Haldane.Model
