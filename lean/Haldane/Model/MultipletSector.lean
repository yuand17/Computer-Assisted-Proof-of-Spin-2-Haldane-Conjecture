import Haldane.Model.SpinLadder

/-!
# Restriction and extension on a temporal slice

For a matrix commuting with the diagonal spin charge, extension by zero
intertwines each charge block with the full action. This gives a joint
eigenvector at every sector maximum and an upper bound in the other
direction for every joint eigenvector.
-/

noncomputable section
namespace Haldane.Model.Multiplet
open Matrix WithLp

variable {L : ℕ} {T : SliceMat L} {q : Fin (4*L+1)} {e : ℝ}

theorem off (hz : Commute T (axial L)) (i j : Slice L)
    (h : occupation i ≠ occupation j) : T i j = 0 := by
  by_contra hne
  have hm := Bounds.charge_preserved T (axial L) magnetization rfl hz.eq hne
  unfold magnetization at hm
  apply h
  apply Fin.ext
  omega

theorem restrict_action (hz : Commute T (axial L)) (v : Slice L → ℂ) (σ : Sector L q) :
    (T *ᵥ v) σ.val = (sectorOp T q *ᵥ (fun τ : Sector L q => v τ.val)) σ := by
  simp only [Matrix.mulVec, dotProduct, sectorOp, submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun τ => occupation τ = q)
    (fun τ => T σ.val τ * v τ)]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun τ _ => ?_)
  have h : occupation σ.val ≠ occupation τ.val := by
    rw [σ.property]
    exact Ne.symm τ.property
  rw [off hz _ _ h, zero_mul]

theorem restrict_eigen (hz : Commute T (axial L)) {v : Slice L → ℂ}
    (he : T *ᵥ v = (e : ℂ) • v) :
    sectorOp T q *ᵥ (fun σ : Sector L q => v σ.val) = (e : ℂ) • (fun σ => v σ.val) := by
  funext σ
  rw [← restrict_action hz, he]
  rfl

theorem extend_ne {v : Sector L q → ℂ} (hv : v ≠ 0) : extendSector v ≠ 0 := by
  intro h
  apply hv
  funext σ
  rw [← extendSector_on v σ, h]
  rfl

theorem extend_eigen (hz : Commute T (axial L)) {v : Sector L q → ℂ}
    (he : sectorOp T q *ᵥ v = (e:ℂ) • v) :
    T *ᵥ extendSector v = (e:ℂ) • extendSector v := by
  funext σ
  by_cases h : occupation σ = q
  · let s : Sector L q := ⟨σ,h⟩
    change (T *ᵥ extendSector v) s.val = (e:ℂ) • extendSector v s.val
    rw [restrict_action hz, extendSector_on]
    simp only [extendSector_on, he, Pi.smul_apply]
  · rw [Pi.smul_apply, extendSector_off _ _ h, smul_zero]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : occupation τ = q
    · have ht : occupation σ ≠ occupation τ := hτ.symm ▸ h
      rw [off hz _ _ ht, zero_mul]
    · rw [extendSector_off _ _ hτ, mul_zero]

theorem extend_weight (v : Sector L q → ℂ) :
    axial L *ᵥ extendSector v = (((q.val:ℤ)-2*L:ℤ):ℂ) • extendSector v := by
  funext σ
  rw [axial, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : occupation σ = q
  · rw [magnetization, h]
  · rw [extendSector_off _ _ h, mul_zero, mul_zero]

theorem restrict_ne {v : Slice L → ℂ} (hv : v ≠ 0)
    (hs : ∀ σ, occupation σ ≠ q → v σ = 0) : (fun σ : Sector L q => v σ.val) ≠ 0 := by
  intro h
  apply hv
  funext σ
  by_cases he : occupation σ = q
  · exact congrFun h ⟨σ,he⟩
  · exact hs σ he

theorem weight_support {v : Slice L → ℂ}
    (hw : axial L *ᵥ v = (((q.val:ℤ)-2*L:ℤ):ℂ) • v) :
    ∀ σ, occupation σ ≠ q → v σ = 0 := by
  intro σ hσ
  have hx := congrFun hw σ
  rw [axial, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hx
  by_contra hne
  have hm := Int.cast_injective (α := ℂ) (mul_right_cancel₀ hne hx)
  unfold magnetization at hm
  apply hσ
  apply Fin.ext
  omega

theorem eigen_index {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {v : ι → ℂ} (hv : v ≠ 0)
    (he : M *ᵥ v = (e : ℂ) • v) : ∃ i : ι, hM.eigenvalues i = e := by
  change e ∈ Set.range hM.eigenvalues
  rw [← hM.spectrum_real_eq_range_eigenvalues, ← spectrum.algebraMap_mem_iff ℂ,
      ← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩

theorem max_attained (hT : T.IsHermitian) (hz : Commute T (axial L)) (q : Fin (4*L+1)) :
    ∃ v : Slice L → ℂ, v ≠ 0 ∧ T *ᵥ v = (sectorMax hT q : ℂ) • v ∧
      axial L *ᵥ v = (((q.val:ℤ)-2*L:ℤ):ℂ) • v := by
  let B := hT.submatrix (Subtype.val : Sector L q → Slice L)
  let F : Fin (Fintype.card (Sector L q)) ≃ Sector L q := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i := F ⟨0, Fintype.card_pos_iff.mpr (sector_nonempty L q)⟩
  have hi : B.eigenvalues i = sectorMax hT q := by
    unfold IsHermitian.eigenvalues sectorMax
    exact congrArg _ (F.symm_apply_apply _)
  refine ⟨_, extend_ne ((ofLp_eq_zero 2).ne.2 (B.eigenvectorBasis.orthonormal.ne_zero i)),
    extend_eigen hz ?_, extend_weight _⟩
  rw [Complex.coe_smul, ← hi]
  exact B.mulVec_eigenvectorBasis i

theorem le_max (hT : T.IsHermitian) (hz : Commute T (axial L)) (q : Fin (4*L+1))
    {v : Slice L → ℂ} (hv : v ≠ 0) (he : T *ᵥ v = (e:ℂ) • v)
    (hw : axial L *ᵥ v = (((q.val:ℤ)-2*L:ℤ):ℂ) • v) : e ≤ sectorMax hT q := by
  have B := hT.submatrix (Subtype.val : Sector L q → Slice L)
  obtain ⟨i,h⟩ := eigen_index B (restrict_ne hv (weight_support hw)) (restrict_eigen hz he)
  rw [← h]
  unfold IsHermitian.eigenvalues sectorMax
  exact B.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))

end Haldane.Model.Multiplet
