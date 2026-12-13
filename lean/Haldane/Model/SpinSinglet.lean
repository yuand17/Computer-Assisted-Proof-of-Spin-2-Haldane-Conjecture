import Haldane.Model.SpinField

/-!
# The unique spin-zero ground state

The block field bound puts the entire ground space in charge zero.
Total rotations preserve that space. Applying the two commutators with
the longitudinal generator then annihilates the transverse components.
The argument is independent of any finite numerical input.
-/
namespace Haldane.Model
open Matrix CertifiedGaps

variable {L : ℕ}

private theorem z_annihilates (hn : RingSize L) (v : (Fin L → Fin 5) → ℂ)
    (he : model.hamiltonian L *ᵥ v = (levels model L 0 : ℂ) • v) :
    totalSpin L 2 *ᵥ v = 0 := by
  have hL : 2 ≤ L := by have := hn.1; omega
  let U := piTensor fun _ : Fin L ↦ szBasis
  have hu : Uᴴ * U = 1 := piTensor_const_conjTranspose_mul_self szBasis szBasis_unitary
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  let x := Uᴴ *ᵥ v
  have hx : U *ᵥ x = v := by unfold x; rw [mulVec_mulVec, hu', one_mulVec]
  have hxE : magneticHamiltonian L *ᵥ x = (levels model L 0 : ℂ) • x := by
    rw [← conj_spin_ring (by omega : L ≠ 1)]
    change (Uᴴ * model.hamiltonian L * U) *ᵥ x = _
    rw [← mulVec_mulVec, hx, ← mulVec_mulVec, he, mulVec_smul]
  have hneut := ground_neutral hL (field_floor L hn) hxE
  have hz : (Uᴴ * totalSpin L 2 * U) *ᵥ x = 0 := by
    rw [conj_total_magnetic]
    funext σ
    rw [mulVec_diagonal]
    by_cases hσ : occupation σ = zeroCharge L
    · simp [magnetization, hσ, zeroCharge]
    · simp [hneut σ hσ]
  have h := congrArg (fun y => U *ᵥ y) hz
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul,
    ← mulVec_mulVec, hx, mulVec_zero] at h
  exact h

/-- Every ground vector is killed by all three total-spin generators. -/
theorem ground_singlet (hn : RingSize L) (v : (Fin L → Fin 5) → ℂ)
    (he : model.hamiltonian L *ᵥ v = (levels model L 0 : ℂ) • v) (a : Fin 3) :
    totalSpin L a *ᵥ v = 0 := by
  have hL : 2 ≤ L := by have := hn.1; omega
  have hz := z_annihilates hn v he
  have hz' (b : Fin 3) : totalSpin L 2 *ᵥ totalSpin L b *ᵥ v = 0 := by
    apply z_annihilates hn
    rw [mulVec_mulVec, ← (commutes_totalSpin hL b).eq, ← mulVec_mulVec, he, mulVec_smul]
  have hyz := congrArg (fun A : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ => A *ᵥ v)
    (total_comm_yz L)
  have hzx := congrArg (fun A : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ => A *ᵥ v)
    (total_comm_zx L)
  simp only [sub_mulVec, ← mulVec_mulVec, hz', hz, mulVec_zero, sub_zero, smul_mulVec,
    eq_comm (a := (0 : (Fin L → Fin 5) → ℂ)), smul_eq_zero, Complex.I_ne_zero,
    false_or] at hyz hzx
  fin_cases a
  · exact hyz
  · exact hzx
  · exact hz

/-- A local spin applied to any ground vector is perpendicular to the
ground space. Use the total generators on the two sides of the pairing. -/
theorem local_orthogonal (hn : RingSize L) (j : Fin L) (a : Fin 3)
    (v : (Fin L → Fin 5) → ℂ)
    (he : model.hamiltonian L *ᵥ v = (levels model L 0 : ℂ) • v)
    (g : (Fin L → Fin 5) → ℂ)
    (hg : model.hamiltonian L *ᵥ g = (levels model L 0 : ℂ) • g) :
    star g ⬝ᵥ (siteOp j (S a) *ᵥ v) = 0 := by
  suffices ∀ b c d, S b * S c - S c * S b = Complex.I • S d →
      star g ⬝ᵥ (siteOp j (S d) *ᵥ v) = 0 by
    fin_cases a
    · exact this 1 2 0 comm_yz
    · exact this 2 0 1 comm_zx
    · exact this 0 1 2 comm_xy
  intro b c d h
  have hlocal : siteOp j (Complex.I • S d) = Complex.I • siteOp j (S d) := by
    ext σ τ
    simp only [siteOp_apply, Matrix.smul_apply]
    split_ifs <;> simp
  have hz : star g ᵥ* totalSpin L b = 0 := by
    have hz' := congrArg star (ground_singlet hn g hg b)
    rwa [star_mulVec, (totalSpin_isHermitian L b).eq, star_zero] at hz'
  have hc := congrArg (fun A => star g ⬝ᵥ (A *ᵥ v)) (total_site_comm j b (S c))
  simp only [h, hlocal, sub_mulVec, ← mulVec_mulVec, ground_singlet hn v he b,
    mulVec_zero, sub_zero, smul_mulVec, dotProduct_smul, smul_eq_mul] at hc
  rw [dotProduct_mulVec, hz, zero_dotProduct] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_left Complex.I_ne_zero

end Haldane.Model
