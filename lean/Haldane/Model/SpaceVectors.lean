import Haldane.Model.SpaceMinorBlock
import Haldane.Model.MultipletSector
import Haldane.Model.SpinPairing

/-!
# From real transfer blocks to signed spin vectors

The spin algebra acts on complex vectors. Use the real transfer eigenbasis
to obtain the sector comparison and the positive vector. Positivity after
applying the square root of the first layer suffices for singlet overlap:
that square root commutes with the lowering operator.
-/
noncomputable section
namespace Haldane.Model
open Matrix
open scoped MatrixOrder ComplexOrder

variable {L : ℕ} {A B : RealSliceMat L}

abbrev spinTransfer (A B : RealSliceMat L) : SliceMat L :=
  (Minor.transfer A B).map Complex.ofReal

theorem spinTransfer_hermitian (hA : A.PosDef) (hB : B.PosDef) :
    (spinTransfer A B).IsHermitian :=
  Minor.complex_hermitian (Minor.transfer_pos hA hB).isHermitian

private theorem sqrt_spin_commute (hA : A.PosDef) {X : SliceMat L}
    (h : Commute (A.map Complex.ofReal) X) :
    Commute ((CFC.sqrt A).map Complex.ofReal) X := by
  rw [Minor.sqrt_complex hA, CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

theorem spinTransfer_commute (hA : A.PosDef) {X : SliceMat L}
    (ha : Commute (A.map Complex.ofReal) X) (hb : Commute (B.map Complex.ofReal) X) :
    Commute (spinTransfer A B) X := by
  change Commute ((CFC.sqrt A * B * CFC.sqrt A).map Complex.ofRealHom) X
  rw [Matrix.map_mul, Matrix.map_mul]
  have hs := sqrt_spin_commute hA ha
  exact (hs.mul_left hb).mul_left hs

private theorem sector_cast (hA : A.PosDef) (ha : PreservesCharge A) (hb : PreservesCharge B)
    (q : Fin (4*L+1)) :
    sectorOp (spinTransfer A B) q = (spaceSector A B q).map Complex.ofReal := by
  rw [← spaceSector_eq hA ha hb]
  exact Matrix.submatrix_map _ _ _ _

private theorem equal_ranks {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} {Y : Matrix ι ι ℝ} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : X = Y.map Complex.ofReal) : hx.eigenvalues₀ = hy.eigenvalues₀ := by
  subst X
  exact Minor.complex_eigenvalues hy

theorem spaceSector_ranks (hA : A.PosDef) (hB : B.PosDef) (ha : PreservesCharge A)
    (hb : PreservesCharge B) (q : Fin (4*L+1)) :
    ((spinTransfer_hermitian hA hB).submatrix (Subtype.val : Sector L q → Slice L)).eigenvalues₀ =
      (spaceSector_pos hA hB q).isHermitian.eigenvalues₀ :=
  equal_ranks _ _ (sector_cast hA ha hb q)

theorem spaceSector_max (hA : A.PosDef) (hB : B.PosDef) (ha : PreservesCharge A)
    (hb : PreservesCharge B) (q : Fin (4*L+1)) :
    sectorMax (spinTransfer_hermitian hA hB) q = spaceTop hA hB q :=
  congrFun (spaceSector_ranks hA hB ha hb q) (firstRank q)

private theorem cast_action {ι : Type} [Fintype ι] (X : Matrix ι ι ℝ) (v : ι → ℝ) :
    X.map Complex.ofReal *ᵥ (fun i => (v i : ℂ)) = fun i => ((X *ᵥ v) i : ℂ) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- A neutral top vector with nonzero overlap with the signed singlet,
even when a charged eigenvalue coincides with the top. -/
theorem space_neutral_witness (hL : 2 ≤ L) (he : Even L)
    (hA : A.PosDef) (hB : B.PosDef) (ha : PreservesCharge A) (hb : PreservesCharge B)
    (hz : Commute (spinTransfer A B) (axial L))
    (haz : Commute (A.map Complex.ofReal) (axial L))
    (hap : Commute (A.map Complex.ofReal) (signedPlus L))
    (hv : ∃ v : Sector L (zeroCharge L) → ℝ, v ≠ 0 ∧
      spaceSector A B (zeroCharge L) *ᵥ v = spaceTop hA hB (zeroCharge L) • v ∧
      ∀ i, 0 < (CFC.sqrt (spaceBlock A (zeroCharge L)) *ᵥ v) i) :
    ∃ x : Slice L → ℂ, x ≠ 0 ∧
      spinTransfer A B *ᵥ x = (sectorMax (spinTransfer_hermitian hA hB) (zeroCharge L) : ℂ) • x ∧
      axial L *ᵥ x = 0 ∧ ¬ ∃ w, x = (signedPlus L)ᴴ *ᵥ w := by
  obtain ⟨v, hv, hev, hp⟩ := hv
  let q := zeroCharge L
  let y : Sector L q → ℂ := fun i => v i
  have hy : y ≠ 0 := by
    intro h
    exact hv (funext fun i => Complex.ofReal_eq_zero.mp (congrFun h i))
  rw [spaceSector_max hA hB ha hb]
  refine ⟨extendSector y, Multiplet.extend_ne hy, Multiplet.extend_eigen hz ?_, ?_, ?_⟩
  · rw [sector_cast hA ha hb, cast_action, hev]
    funext i
    simp [y]
  · simpa [q, zeroCharge] using Multiplet.extend_weight y
  · let S := (CFC.sqrt A).map Complex.ofReal
    have hpos (i : Sector L q) : 0 < ((S *ᵥ extendSector y) i.val).re := by
      rw [Multiplet.restrict_action (sqrt_spin_commute hA haz)]
      have hs : sectorOp S q = (CFC.sqrt (spaceBlock A q)).map Complex.ofReal := by
        rw [← spaceBlock_sqrt hA ha]
        exact Matrix.submatrix_map _ _ _ _
      rw [hs]
      simp only [extendSector_on, y, cast_action, Complex.ofReal_re]
      exact hp i
    have hstar : Commute S (signedPlus L)ᴴ := by
      have hc := (sqrt_spin_commute hA hap).star_star
      have hs : S.IsHermitian :=
        Minor.complex_hermitian (Minor.sqrt_posDef hA).isHermitian
      change Commute Sᴴ (signedPlus L)ᴴ at hc
      rwa [hs.eq] at hc
    rintro ⟨w, hw⟩
    apply singlet_overlap hL he _ hpos
    exact ⟨S *ᵥ w, by rw [hw, mulVec_mulVec, hstar.eq, mulVec_mulVec]⟩

end Haldane.Model
