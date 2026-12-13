import Haldane.Model.SpinSymmetry

/-!
# Sum rules for local spin trials

The Casimir gives six per site. In the sandwich of one exchange bond,
each of its endpoints contributes five instead of six.
-/
namespace Haldane.Model
open Matrix CertifiedGaps

variable {n : ℕ}

private theorem local_sum (j : Fin n) (A : Fin 3 → Matrix (Fin 5) (Fin 5) ℂ) :
    (∑ a, siteOp j (A a)) = siteOp j (∑ a, A a) := by
  ext σ τ
  simp only [Matrix.sum_apply, siteOp_apply]
  split_ifs <;> simp

private theorem local_smul (j : Fin n) (c : ℂ) (A : Matrix (Fin 5) (Fin 5) ℂ) :
    siteOp j (c • A) = c • siteOp j A := by
  ext σ τ
  simp only [siteOp_apply, Matrix.smul_apply]
  split_ifs <;> simp

private theorem local_mul (j : Fin n) (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    siteOp j A * siteOp j B = siteOp j (A * B) := by
  rw [siteOp, siteOp, siteOp, piTensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

private theorem off_site {j k : Fin n} (h : j ≠ k) (a b : Fin 3) :
    siteOp j (S a) * siteOp k (S b) = siteOp k (S b) * siteOp j (S a) := by
  rw [siteOp, siteOp, piTensor_mul, piTensor_mul]
  congr 1
  funext i
  by_cases hi : i = j
  · subst i; simp [h]
  · simp [hi]

private theorem local_casimir (j : Fin n) :
    (∑ a, siteOp j (S a) * siteOp j (S a)) = (6:ℂ) • 1 := by
  simp_rw [local_mul]
  rw [local_sum, casimir, local_smul]
  simp only [siteOp, ite_self, piTensor_one]

theorem sum_local_norms :
    (∑ j : Fin n, ∑ a : Fin 3, siteOp j (S a) * siteOp j (S a)) =
      (6*(n:ℂ)) • (1 : Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ) := by
  simp_rw [local_casimir]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem spin_sandwich (b : Fin 3) :
    (∑ a, S a * S b * S a) = (5:ℂ) • S b := by
  have hc : (∑ a, (S a * S b - S b * S a) * S a) = -S b := by
    have h10 : S 1 * S 0 - S 0 * S 1 = (-Complex.I) • S 2 := by
      rw [← neg_sub (S 0 * S 1), comm_xy, neg_smul]
    have h21 : S 2 * S 1 - S 1 * S 2 = (-Complex.I) • S 0 := by
      rw [← neg_sub (S 1 * S 2), comm_yz, neg_smul]
    have h02 : S 0 * S 2 - S 2 * S 0 = (-Complex.I) • S 1 := by
      rw [← neg_sub (S 2 * S 0), comm_zx, neg_smul]
    rw [Fin.sum_univ_three]
    fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sub_self, zero_mul, zero_add,
        add_zero, comm_xy, comm_yz, comm_zx, h10, h21, h02, Matrix.smul_mul, neg_smul, neg_mul]
    · rw [add_comm, ← sub_eq_add_neg, ← smul_sub, comm_yz, smul_smul, Complex.I_mul_I, neg_one_smul]
    · rw [← sub_eq_add_neg, ← smul_sub, comm_zx, smul_smul, Complex.I_mul_I, neg_one_smul]
    · rw [add_comm, ← sub_eq_add_neg, ← smul_sub, comm_xy, smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [sub_mul, Finset.sum_sub_distrib, Matrix.mul_assoc, ← Finset.mul_sum,
    casimir, Matrix.mul_smul, Matrix.mul_one] at hc
  simp only [Matrix.mul_assoc]
  rw [sub_eq_iff_eq_add.mp hc, ← neg_one_smul ℂ (S b), ← add_smul]
  norm_num

private theorem local_sandwich (j : Fin n) (b : Fin 3) :
    (∑ a, siteOp j (S a) * siteOp j (S b) * siteOp j (S a)) = (5:ℂ) • siteOp j (S b) := by
  simp_rw [local_mul]
  rw [local_sum, spin_sandwich, local_smul]

private theorem sandwich_term {i k : Fin n} (hik : i ≠ k) (j : Fin n) (b : Fin 3) :
    (∑ a, siteOp j (S a) * (siteOp i (S b) * siteOp k (S b)) * siteOp j (S a)) =
      ((6:ℂ) - (if j = i then 1 else 0) - (if j = k then 1 else 0)) •
        (siteOp i (S b) * siteOp k (S b)) := by
  by_cases hi : j = i
  · subst j
    simp only [ite_true, ite_eq_right hik, ← Matrix.mul_assoc]
    have he (a : Fin 3) : siteOp i (S a) * siteOp i (S b) * siteOp k (S b) * siteOp i (S a) =
        siteOp i (S a) * siteOp i (S b) * siteOp i (S a) * siteOp k (S b) := by
      rw [Matrix.mul_assoc _ (siteOp k _), off_site hik.symm, ← Matrix.mul_assoc]
    simp_rw [he]
    rw [← Finset.sum_mul, local_sandwich, Matrix.smul_mul]
    norm_num
  simp_rw [← Matrix.mul_assoc (siteOp j _) (siteOp i _), off_site hi, Matrix.mul_assoc,
    ← Finset.mul_sum]
  by_cases hk : j = k
  · subst j
    simp_rw [← Matrix.mul_assoc (siteOp k _) (siteOp k _)]
    rw [local_sandwich, Matrix.mul_smul]
    norm_num [hi]
  simp_rw [← Matrix.mul_assoc (siteOp j _) (siteOp k _), off_site hk, Matrix.mul_assoc,
    ← Finset.mul_sum, local_casimir]
  norm_num [hi, hk, Matrix.mul_smul]

private theorem sandwich_bond {i k : Fin n} (hik : i ≠ k) :
    (∑ j : Fin n, ∑ a : Fin 3, siteOp j (S a) * bondOp i k exchange * siteOp j (S a)) =
      (6*(n:ℂ)-2) • bondOp i k exchange := by
  rw [exchange, bondOp_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, site_bond hik]
  rw [Finset.sum_comm_cycle, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [sandwich_term hik, ← Finset.sum_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_ite_eq']
  congr 1
  ring

theorem sum_local_sandwich (hn : 2 ≤ n) :
    (∑ j : Fin n, ∑ a : Fin 3, siteOp j (S a) * model.hamiltonian n * siteOp j (S a)) =
      (6*(n:ℂ)-2) • model.hamiltonian n := by
  rw [hamiltonian_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => sandwich_bond (ne_finRotate hn i)

end Haldane.Model
