import Haldane.Model.MinorSigned

/-! Conjugating the physical Hamiltonian by the Marshall signs leaves
the longitudinal term fixed and reverses the transverse exchange. -/

namespace Haldane.Model.Minor
open Matrix CertifiedGaps
open scoped Kronecker

variable {L : ℕ}

theorem signed_bond_entry (hL : 2 ≤ L) (he : Even L) (j k : Fin L)
    (hk : k = finRotate L j) (σ τ : Fin L → Fin 5) :
    (subSign σ : ℂ) * bondOp j k magneticExchange σ τ * (subSign τ : ℂ) =
      bondOp j k (magneticZ ⊗ₖ magneticZ - (1/2 : ℂ) •
        (raising ⊗ₖ raisingᴴ + raisingᴴ ⊗ₖ raising)) σ τ := by
  simp only [bondOp, of_apply]
  split
  · next hoff =>
    let s := ((subSign σ * subSign τ : ℝ) : ℂ)
    have hz : s * (magneticZ (σ j) (τ j) * magneticZ (σ k) (τ k)) =
        magneticZ (σ j) (τ j) * magneticZ (σ k) (τ k) := by
      by_cases hj : σ j = τ j
      · by_cases hk' : σ k = τ k
        · have eq : σ = τ := by
            funext i
            by_cases h : i = j
            · rw [h, hj]
            by_cases h' : i = k
            · rw [h', hk']
            exact hoff i h h'
          have hs : s = 1 := by
            unfold s
            rw [eq, ← sq, subSign_sq, Complex.ofReal_one]
          rw [hs, one_mul]
        · simp [magneticZ, hk']
      · simp [magneticZ, hj]
    have hflip (hj : (σ j).val = (τ j).val + 1 ∨ (τ j).val = (σ j).val + 1)
        (hk' : (σ k).val = (τ k).val + 1 ∨ (τ k).val = (σ k).val + 1) : s = -1 := by
      unfold s
      rw [subSign_change hL he σ τ j k hk hoff hj hk']
      norm_num
    have hr : s * (raising (σ j) (τ j) * raisingᴴ (σ k) (τ k)) =
        -(raising (σ j) (τ j) * raisingᴴ (σ k) (τ k)) := by
      by_cases hj : (σ j).val = (τ j).val + 1
      · by_cases hk' : (τ k).val = (σ k).val + 1
        · rw [hflip (.inl hj) (.inr hk'), neg_one_mul]
        · simp [conjTranspose_apply, raising_zero hk']
      · simp [raising_zero hj]
    have hl : s * (raisingᴴ (σ j) (τ j) * raising (σ k) (τ k)) =
        -(raisingᴴ (σ j) (τ j) * raising (σ k) (τ k)) := by
      by_cases hj : (τ j).val = (σ j).val + 1
      · by_cases hk' : (σ k).val = (τ k).val + 1
        · rw [hflip (.inr hj) (.inl hk'), neg_one_mul]
        · simp [raising_zero hk']
      · simp [conjTranspose_apply, raising_zero hj]
    rw [mul_right_comm, ← Complex.ofReal_mul]
    simp only [magneticExchange, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, kroneckerMap_apply]
    rw [mul_add, hz, mul_left_comm s, mul_add s, hr, hl, ← neg_add, mul_neg, sub_eq_add_neg]
  · simp

theorem signedHamiltonian_eq (hL : 2 ≤ L) (he : Even L) :
    signedHamiltonian L = ∑ i : Fin L, bondOp i (finRotate L i)
      (magneticZ ⊗ₖ magneticZ - (1/2 : ℂ) •
        (raising ⊗ₖ raisingᴴ + raisingᴴ ⊗ₖ raising)) := by
  ext σ τ
  unfold signedHamiltonian magneticHamiltonian ringHamiltonian
  rw [mul_diagonal, diagonal_mul, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => signed_bond_entry hL he i _ rfl σ τ

end Haldane.Model.Minor
