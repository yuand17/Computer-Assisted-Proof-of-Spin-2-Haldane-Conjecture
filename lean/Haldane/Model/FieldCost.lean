import Haldane.Model.FieldTerms

/-!
# The constant longitudinal field in the sum of bond squares

Expand each of the three squares separately. The two diagonal pieces
give 6 times the norm squared each by the spin-two Casimir. The two cross
terms give twice the exchange. Both endpoints of every bond enter the
longitudinal field term.
-/
noncomputable section
namespace Haldane.Model.Field
open Matrix CertifiedGaps

variable {n : ℕ}
private abbrev Vec (n : ℕ) := (Fin n → Fin 5) → ℂ
private abbrev Op (n : ℕ) := Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ

private def q (v : Vec n) (A : Op n) := (star v ⬝ᵥ (A *ᵥ v)).re

private theorem q_sum {ι : Type} [Fintype ι] (v : Vec n) (A : ι → Op n) :
    (∑ i, q v (A i)) = q v (∑ i, A i) := by
  simp only [q, sum_mulVec, dotProduct_sum, Complex.re_sum]

private theorem cross (v : Vec n) {A : Op n} (ha : A.IsHermitian) (B : Op n) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ ((A*B) *ᵥ v) := by
  rw [star_mulVec, ha.eq, ← dotProduct_mulVec, mulVec_mulVec]

private theorem real_symm (u v : Vec n) :
    (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  rw [Matrix.star_dotProduct, Complex.star_def, Complex.conj_re]

private theorem expand (v : Vec n) {A B : Op n} (ha : A.IsHermitian)
    (hb : B.IsHermitian) (b : ℝ) :
    weight (A *ᵥ v + B *ᵥ v - (b : ℂ) • v) =
    q v (A*A) + q v (B*B) + 2 * q v (A*B) + b^2 * weight v -
      2*b*(q v A + q v B) := by
  unfold q weight
  simp only [star_sub, star_add, star_smul, sub_dotProduct, add_dotProduct,
    dotProduct_sub, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [real_symm (B *ᵥ v) (A *ᵥ v), real_symm (A *ᵥ v) v, real_symm (B *ᵥ v) v,
    cross v ha A, cross v hb B, cross v ha B]
  ring

private theorem lift_sum (i : Fin n) (A : Fin 3 → Matrix (Fin 5) (Fin 5) ℂ) :
    (∑ a, siteOp i (A a)) = siteOp i (∑ a, A a) := by
  ext σ τ
  simp only [Matrix.sum_apply, siteOp_apply]
  split_ifs <;> simp

private theorem site_square (i : Fin n) (a : Fin 3) :
    siteOp i (S a) * siteOp i (S a) = siteOp i (S a * S a) := by
  rw [siteOp, siteOp, piTensor_mul]
  congr 1
  funext j
  split_ifs <;> simp

private theorem casimir_site (i : Fin n) (v : Vec n) :
    (∑ a, q v (siteOp i (S a) * siteOp i (S a))) = 6 * weight v := by
  simp_rw [site_square]
  have ho : siteOp i ((6 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)) = (6 : ℂ) • (1 : Op n) := by
    have h1 : siteOp i (1 : Matrix (Fin 5) (Fin 5) ℂ) = 1 := by
      simp only [siteOp, ite_self, piTensor_one]
    rw [← h1]
    ext σ τ
    simp only [siteOp_apply, Matrix.smul_apply]
    split_ifs <;> simp
  rw [q_sum, lift_sum, casimir, ho, q, weight, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  simp

private theorem segment_eq {i j : Fin n} (h : i ≠ j) (b : ℝ) (v : Vec n) :
    segment i j b v = 2 * q v (bondOp i j exchange) + (12+b^2)*weight v -
      2*b*(q v (siteOp i (S 2)) + q v (siteOp j (S 2))) := by
  unfold segment
  simp_rw [expand v (siteOp_isHermitian i (S_isHermitian _))
    (siteOp_isHermitian j (S_isHermitian _))]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, casimir_site, casimir_site, ← Finset.mul_sum, q_sum, exchange,
    bondOp_sum]
  simp_rw [site_bond h]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num
  ring

/-- A constant field on all bonds couples to twice the total magnetization. -/
theorem constant_cost (hn : 2 ≤ n) (b : ℝ) (v : (Fin n → Fin 5) → ℂ) :
    cost (fun _ => b) v = 2 * (star v ⬝ᵥ ((model.hamiltonian n) *ᵥ v)).re +
      (12 * (n : ℝ) + (n : ℝ)*b^2) * weight v -
      4*b*(star v ⬝ᵥ (totalSpin n 2 *ᵥ v)).re := by
  change cost _ v = 2 * q v (model.hamiltonian n) + _ - 4*b*q v (totalSpin n 2)
  unfold cost
  simp_rw [segment_eq (ne_finRotate hn _)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp (finRotate n)
      (fun j => q v (siteOp j (S 2))), q_sum, q_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hamiltonian_sum]
  change _ = _ + _ - 4*b*q v (∑ i : Fin n, siteOp i (S 2))
  ring

end Haldane.Model.Field
