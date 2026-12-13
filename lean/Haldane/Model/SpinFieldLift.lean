import Haldane.Model.SpinSector
import Haldane.Bounds.TrialSector

/-!
# Simultaneous diagonalization by occupation

An eigenvector in any magnetic block yields a nonzero joint eigenvector
of the physical Hamiltonian and the longitudinal total spin, with the
occupation shifted by precisely 2L. This also identifies the field
coupling used in the reflection bound.
-/

noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps

/-- Total longitudinal spin in the magnetic product basis. -/
theorem conj_total_magnetic (L : ℕ) :
    (piTensor fun _ : Fin L ↦ szBasis)ᴴ * totalSpin L 2 *
      (piTensor fun _ : Fin L ↦ szBasis) =
      diagonal (fun σ : Fin L → Fin 5 => (magnetization σ : ℂ)) := by
  rw [← Bounds.total_magnetic_diagonal, totalSpin, siteSum, siteSum,
    Finset.mul_sum, Finset.sum_mul, conjTranspose_piTensor]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := conj_siteOp (fun _ : Fin L ↦ szBasisᴴ)
    (fun _ => by rw [conjTranspose_conjTranspose, szBasis_unitary]) j (S 2)
  simpa only [conjTranspose_conjTranspose, conj_z] using h

/-- A block eigenvector, extended by zero and rotated to the quadrupole basis. -/
theorem lift_charge {L : ℕ} (hL : 2 ≤ L) (q : Fin (4*L+1)) (e : ℝ)
    (v : Sector L q → ℂ) (hv : v ≠ 0) (he : magneticBlock L q *ᵥ v = (e : ℂ) • v) :
    ∃ w : (Fin L → Fin 5) → ℂ, w ≠ 0 ∧ model.hamiltonian L *ᵥ w = (e : ℂ) • w ∧
      totalSpin L 2 *ᵥ w = (((q.val : ℝ) - 2*L : ℝ) : ℂ) • w := by
  obtain ⟨x, hx, hE, hq⟩ := lift_sector hL v hv he
  let U := piTensor fun _ : Fin L ↦ szBasis
  have hu : Uᴴ * U = 1 := piTensor_const_conjTranspose_mul_self szBasis szBasis_unitary
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  have transport {A B : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ}
      (h : Uᴴ * A * U = B) {a : ℂ} (hB : B *ᵥ x = a • x) :
      A *ᵥ U *ᵥ x = a • (U *ᵥ x) := by
    have hAB : A * U = U * B := by
      rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul]
    rw [mulVec_mulVec, hAB, ← mulVec_mulVec, hB, mulVec_smul]
  refine ⟨U *ᵥ x, ?_, transport (conj_spin_ring (by omega : L ≠ 1)) hE,
    transport (conj_total_magnetic L) ?_⟩
  · intro h
    have hz := congrArg (fun y ↦ Uᴴ *ᵥ y) h
    exact hx (by simpa only [mulVec_mulVec, hu, one_mulVec, mulVec_zero] using hz)
  · funext σ
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hσ : occupation σ = q
    · simp [magnetization, hσ]
    · simp [hq σ hσ]

end Haldane.Model
