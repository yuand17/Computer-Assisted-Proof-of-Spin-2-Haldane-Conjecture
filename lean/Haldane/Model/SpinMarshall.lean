import Haldane.Model.SpinCharge

/-!
# Marshall signs on the even spin-two ring

Moving one magnetic quantum across a bond changes exactly one odd-site
occupation by one. It therefore reverses the sign of that matrix element,
including at the closing bond of an even ring.
-/

noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps
open scoped Kronecker

variable {L : ℕ}

/-- Product of parity signs on the odd sublattice. -/
def subSign (σ : Fin L → Fin 5) : ℝ :=
  ∏ i : Fin L, if Odd i.val then (-1 : ℝ) ^ (σ i).val else 1

private theorem parity_sq (a : ℕ) : ((-1 : ℝ) ^ a) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem subSign_sq (σ : Fin L → Fin 5) : subSign σ ^ 2 = 1 := by
  rw [subSign, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  split
  · exact parity_sq _
  · simp

private theorem parity_flip {a b : ℕ} (h : a = b + 1 ∨ b = a + 1) :
    (-1 : ℝ)^a * (-1 : ℝ)^b = -1 := by
  rcases h with rfl | rfl
  · rw [pow_succ, mul_right_comm, ← sq, parity_sq, one_mul]
  · rw [mul_comm, pow_succ, mul_right_comm, ← sq, parity_sq, one_mul]

theorem subSign_change (hL : 2 ≤ L) (he : Even L) (σ τ : Fin L → Fin 5)
    (j k : Fin L) (hk : k = finRotate L j)
    (hoff : ∀ i, i ≠ j → i ≠ k → σ i = τ i)
    (hj : (σ j).val = (τ j).val + 1 ∨ (τ j).val = (σ j).val + 1)
    (hk' : (σ k).val = (τ k).val + 1 ∨ (τ k).val = (σ k).val + 1) :
    subSign σ * subSign τ = -1 := by
  have hne : j ≠ k := hk.symm ▸ ne_finRotate hL j
  have hop : Odd k.val ↔ ¬Odd j.val := by rw [hk, odd_finRotate_iff he]
  have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩
  rw [subSign, subSign, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ hmem, Finset.prod_eq_one (s := (Finset.univ.erase j).erase k) ?_]
  · by_cases h : Odd j.val
    · simp [h, hop, parity_flip hj]
    · simp [h, hop, parity_flip hk']
  · intro i hi
    obtain ⟨hik, hi⟩ := Finset.mem_erase.mp hi
    rw [hoff i (Finset.mem_erase.mp hi).1 hik, ← sq]
    split
    · exact parity_sq _
    · simp

private theorem raising_positive {a b : Fin 5} (h : a.val = b.val + 1) :
    ∃ x : ℝ, 0 < x ∧ raising a b = (x : ℂ) := by
  refine ⟨(raising a b).re, ?_, ?_⟩
  all_goals fin_cases a <;> fin_cases b <;> simp [raising] at h ⊢

private theorem exchange_positive {a b c d : Fin 5}
    (h₁ : a.val = c.val + 1) (h₂ : d.val = b.val + 1) :
    0 < (magneticExchange (a,b) (c,d)).re := by
  have hz : magneticZ a c = 0 := diagonal_apply_ne _ (by omega)
  have hc : raising c a = 0 := raising_zero (by omega)
  obtain ⟨x, hx, ex⟩ := raising_positive h₁
  obtain ⟨y, hy, ey⟩ := raising_positive h₂
  simp only [magneticExchange, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
    hz, hc, ex, ey, conjTranspose_apply, star_zero, zero_mul, zero_add, add_zero, smul_eq_mul]
  simp
  positivity

private theorem exchange_zero {a b c d : Fin 5} (hne : a ≠ c ∨ b ≠ d)
    (hm : ¬((a.val = c.val + 1 ∧ d.val = b.val + 1) ∨
            (c.val = a.val + 1 ∧ b.val = d.val + 1))) :
    magneticExchange (a,b) (c,d) = 0 := by
  have hz : magneticZ a c * magneticZ b d = 0 := by
    rcases hne with h | h <;> simp [magneticZ, h]
  have hf : raising a c * raisingᴴ b d = 0 := by
    by_cases h : a.val = c.val + 1
    · rw [conjTranspose_apply, raising_zero (fun e => hm (.inl ⟨h, e⟩)), star_zero, mul_zero]
    · rw [raising_zero h, zero_mul]
  have hg : raisingᴴ a c * raising b d = 0 := by
    by_cases h : b.val = d.val + 1
    · rw [conjTranspose_apply, raising_zero (fun e => hm (.inr ⟨e, h⟩)), star_zero, zero_mul]
    · rw [raising_zero h, mul_zero]
  simp only [magneticExchange, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
    hz, hf, hg, add_zero, smul_zero]

/-- Every legal nearest-neighbor exchange contributes a strictly negative entry. -/
theorem marshall_neg (hL : 2 ≤ L) (he : Even L) (σ τ : Fin L → Fin 5)
    (j k : Fin L) (hk : k = finRotate L j)
    (hoff : ∀ i, i ≠ j → i ≠ k → σ i = τ i)
    (hmove : ((σ j).val = (τ j).val + 1 ∧ (τ k).val = (σ k).val + 1) ∨
      ((τ j).val = (σ j).val + 1 ∧ (σ k).val = (τ k).val + 1)) :
    subSign σ * (bondOp j k magneticExchange σ τ).re * subSign τ < 0 := by
  rw [mul_right_comm, subSign_change hL he σ τ j k hk hoff (by tauto) (by tauto),
    neg_one_mul, neg_lt_zero, bondOp, of_apply, ite_eq_left hoff]
  rcases hmove with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact exchange_positive h₁ h₂
  · rw [← magneticExchange_isHermitian.eq, conjTranspose_apply, Complex.star_def,
      Complex.conj_re]
    exact exchange_positive h₁ h₂

/-- Off-diagonal bond entries in the signed magnetic basis are nonpositive. -/
theorem marshall_nonpos (hL : 2 ≤ L) (he : Even L) (σ τ : Fin L → Fin 5)
    (hne : σ ≠ τ) (j : Fin L) :
    subSign σ * (bondOp j (finRotate L j) magneticExchange σ τ).re * subSign τ ≤ 0 := by
  let k := finRotate L j
  by_cases hoff : ∀ i, i ≠ j → i ≠ k → σ i = τ i
  · by_cases hm : ((σ j).val = (τ j).val + 1 ∧ (τ k).val = (σ k).val + 1) ∨
        ((τ j).val = (σ j).val + 1 ∧ (σ k).val = (τ k).val + 1)
    · exact (marshall_neg hL he σ τ j k rfl hoff hm).le
    have hd : σ j ≠ τ j ∨ σ k ≠ τ k := by
      by_contra! hh
      apply hne
      funext i
      by_cases h : i = j
      · exact h.symm ▸ hh.1
      by_cases h' : i = k
      · exact h'.symm ▸ hh.2
      exact hoff i h h'
    rw [bondOp, of_apply, ite_eq_left hoff, exchange_zero hd hm]
    simp
  · rw [bondOp, of_apply, ite_eq_right hoff]
    simp

end Haldane.Model
