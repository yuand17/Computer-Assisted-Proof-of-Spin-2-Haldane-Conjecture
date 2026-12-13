import Haldane.Model.Spin

/-!
# Exact rotational symmetry on every periodic ring

The one-site spin operators furnish the Lie algebra relations. The
operators on distinct sites commute, and the two commutator terms from
each bond cancel for every generator. Hence the spectrum can be studied
within invariant subspaces of the total spin.
-/

noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps
open scoped Kronecker

def totalSpin (L : ℕ) (a : Fin 3) := siteSum (S a) L

theorem totalSpin_isHermitian (L : ℕ) (a : Fin 3) : (totalSpin L a).IsHermitian :=
  siteSum_isHermitian (S_isHermitian a) L

variable {L : ℕ}

private theorem sameSite (j : Fin L) (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    siteOp j A * siteOp j B = siteOp j (A * B) := by
  rw [siteOp, siteOp, siteOp, piTensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

private theorem distinctSites {j k : Fin L} (hjk : j ≠ k)
    (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    siteOp j A * siteOp k B = siteOp k B * siteOp j A := by
  rw [siteOp, siteOp, piTensor_mul, piTensor_mul]
  congr 1
  funext i
  by_cases h : i = j
  · subst i; simp [hjk]
  · simp [h]

theorem site_bond {j k : Fin L} (hjk : j ≠ k) (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    bondOp j k (A ⊗ₖ B) = siteOp j A * siteOp k B := by
  rw [bondOp_kronecker hjk, siteOp, siteOp, piTensor_mul]
  congr 1
  funext i
  by_cases h : i = j
  · subst i; simp [hjk]
  · simp [h]

/-- Total spin acts on a one-site observable by the local commutator. -/
theorem total_site_comm (j : Fin L) (a : Fin 3) (A : Matrix (Fin 5) (Fin 5) ℂ) :
    totalSpin L a * siteOp j A - siteOp j A * totalSpin L a =
      siteOp j (S a * A - A * S a) := by
  unfold totalSpin siteSum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [sameSite, sameSite]
    ext σ τ
    simp only [Matrix.sub_apply, siteOp_apply]
    split_ifs <;> simp
  · intro k _ hk
    exact sub_eq_zero.mpr (distinctSites hk _ _)
  · simp

private theorem site_scalar (j : Fin L) (c : ℂ) (A : Matrix (Fin 5) (Fin 5) ℂ) :
    siteOp j (c • A) = c • siteOp j A := by
  ext σ τ
  simp only [siteOp_apply, Matrix.smul_apply]
  split_ifs <;> simp

private theorem total_comm {a b c : Fin 3}
    (h : S a * S b - S b * S a = Complex.I • S c) (L : ℕ) :
    totalSpin L a * totalSpin L b - totalSpin L b * totalSpin L a =
      Complex.I • totalSpin L c := by
  rw [show totalSpin L b = ∑ j : Fin L, siteOp j (S b) from rfl,
      show totalSpin L c = ∑ j : Fin L, siteOp j (S c) from rfl,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [total_site_comm, h, site_scalar]

theorem total_comm_xy (L : ℕ) :
    totalSpin L 0 * totalSpin L 1 - totalSpin L 1 * totalSpin L 0 =
      Complex.I • totalSpin L 2 := total_comm comm_xy L

theorem total_comm_yz (L : ℕ) :
    totalSpin L 1 * totalSpin L 2 - totalSpin L 2 * totalSpin L 1 =
      Complex.I • totalSpin L 0 := total_comm comm_yz L

theorem total_comm_zx (L : ℕ) :
    totalSpin L 2 * totalSpin L 0 - totalSpin L 0 * totalSpin L 2 =
      Complex.I • totalSpin L 1 := total_comm comm_zx L

private theorem product_comm (a b : Fin 3) (j k : Fin L) :
    totalSpin L a * (siteOp j (S b) * siteOp k (S b)) -
      siteOp j (S b) * siteOp k (S b) * totalSpin L a =
    siteOp j (S a * S b - S b * S a) * siteOp k (S b) +
      siteOp j (S b) * siteOp k (S a * S b - S b * S a) := by
  rw [← total_site_comm, ← total_site_comm, sub_mul, mul_sub]
  simp only [mul_assoc, sub_add_sub_cancel]

theorem total_bond_comm {j k : Fin L} (hjk : j ≠ k) (a : Fin 3) :
    Commute (totalSpin L a) (bondOp j k exchange) := by
  apply sub_eq_zero.mp
  rw [exchange, bondOp_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [site_bond hjk, product_comm]
  have h10 : S 1 * S 0 - S 0 * S 1 = (-Complex.I) • S 2 := by
    rw [← neg_sub (S 0 * S 1), comm_xy, neg_smul]
  have h21 : S 2 * S 1 - S 1 * S 2 = (-Complex.I) • S 0 := by
    rw [← neg_sub (S 1 * S 2), comm_yz, neg_smul]
  have h02 : S 0 * S 2 - S 2 * S 0 = (-Complex.I) • S 1 := by
    rw [← neg_sub (S 2 * S 0), comm_zx, neg_smul]
  rw [Fin.sum_univ_three]
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sub_self, siteOp_zero, zero_mul,
      mul_zero, comm_xy, comm_yz, comm_zx, h10, h21, h02, site_scalar, Matrix.smul_mul,
      Matrix.mul_smul] <;> simp only [neg_smul] <;> abel

/-- All three components of total spin commute with the actual
periodic Heisenberg Hamiltonian. -/
theorem commutes_totalSpin (hL : 2 ≤ L) (a : Fin 3) :
    Commute (totalSpin L a) (model.hamiltonian L) := by
  rw [hamiltonian_sum]
  show _ * _ = _ * _
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (total_bond_comm (ne_finRotate hL j) a).eq

def totalRaising (L : ℕ) := totalSpin L 0 + Complex.I • totalSpin L 1
def totalLowering (L : ℕ) := totalSpin L 0 - Complex.I • totalSpin L 1

theorem raising_adjoint (L : ℕ) : (totalRaising L)ᴴ = totalLowering L := by
  rw [totalRaising, totalLowering, conjTranspose_add, conjTranspose_smul,
    (totalSpin_isHermitian _ _).eq, (totalSpin_isHermitian _ _).eq, Complex.star_def,
    Complex.conj_I, neg_smul, sub_eq_add_neg]

private theorem comm_zy (L : ℕ) :
    Complex.I • (totalSpin L 2 * totalSpin L 1 - totalSpin L 1 * totalSpin L 2) =
      totalSpin L 0 := by
  rw [← neg_sub (totalSpin L 1 * totalSpin L 2), total_comm_yz, smul_neg, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_neg]

theorem comm_zr (L : ℕ) :
    totalSpin L 2 * totalRaising L - totalRaising L * totalSpin L 2 = totalRaising L := by
  rw [totalRaising, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    add_sub_add_comm, total_comm_zx, ← smul_sub, comm_zy, add_comm]

theorem comm_zl (L : ℕ) :
    totalSpin L 2 * totalLowering L - totalLowering L * totalSpin L 2 = -totalLowering L := by
  rw [totalLowering, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    sub_sub_sub_comm, total_comm_zx, ← smul_sub, comm_zy, neg_sub]

theorem comm_rl (L : ℕ) :
    totalRaising L * totalLowering L - totalLowering L * totalRaising L =
      (2 : ℂ) • totalSpin L 2 := by
  let X := totalSpin L 0
  let Y := totalSpin L 1
  calc
    _ = - (Complex.I • (X * Y - Y * X)) - (Complex.I • (X * Y - Y * X)) := by
      dsimp only [totalRaising, totalLowering, X, Y]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    _ = _ := by
      dsimp only [X, Y]
      rw [total_comm_xy, smul_smul, Complex.I_mul_I, neg_one_smul, two_smul]
      abel

theorem commutes_lowering (hL : 2 ≤ L) :
    Commute (totalLowering L) (model.hamiltonian L) := by
  show totalLowering L * model.hamiltonian L = model.hamiltonian L * totalLowering L
  rw [totalLowering, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    (commutes_totalSpin hL 0).eq, (commutes_totalSpin hL 1).eq]

end Haldane.Model
