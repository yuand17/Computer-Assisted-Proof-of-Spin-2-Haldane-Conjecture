import Haldane

/-!
# The theorem in the conventional magnetic basis

All definitions in the statement below use the five magnetic digits in the
order −2, −1, 0, 1, 2. The proofs identify them with the model in Haldane.
-/
noncomputable section
namespace SpinTwoRing
open Matrix NormedSpace CertifiedGaps
open scoped Kronecker

def Sz : Matrix (Fin 5) (Fin 5) ℂ := diagonal ![-2, -1, 0, 1, 2]

def Sp : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, 0;
     2, 0, 0, 0, 0;
     0, Real.sqrt 6, 0, 0, 0;
     0, 0, Real.sqrt 6, 0, 0;
     0, 0, 0, 2, 0]

def bond := Sz ⊗ₖ Sz + (1/2 : ℂ) • (Sp ⊗ₖ Spᴴ + Spᴴ ⊗ₖ Sp)

/-- Periodic nearest-neighbour exchange, with the closing bond included. -/
def H (J : ℝ) (n : ℕ) : Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ :=
  (J : ℂ) • ∑ i : Fin n, bondOp i (finRotate n i) bond

theorem hermitian (J : ℝ) (n : ℕ) : (H J n).IsHermitian :=
  (Haldane.Model.magneticHamiltonian_isHermitian n).smul (by simp [IsSelfAdjoint])

/-- Ranks start at 0. Reverse mathlib's descending list to count from the ground.
The total function is padded with zero only beyond the Hilbert space dimension. -/
def E (J : ℝ) (n i : ℕ) : ℝ :=
  if hi : i < Fintype.card (Fin n → Fin 5) then
    (hermitian J n).eigenvalues₀ (Fin.rev ⟨i,hi⟩)
  else 0

/-- The four finite inequalities use unit exchange and this per-site shift. -/
def K : ℝ := 4.76124821542906
def x (n : ℕ) : ℝ := E 1 n 0 + n * K
def F (n : ℕ) (t : ℝ) : ℝ :=
  (trace (exp ((-(t : ℂ)) • (H 1 n + ((n:ℂ) * K) • 1)))).re

open Haldane.Model

private theorem same_roots {n : ℕ} (hn : n ≠ 1) (J : ℝ) :
    (H J n).charpoly = (coupledHamiltonian model J n).charpoly := by
  let U := piTensor fun _ : Fin n => szBasis
  have hu : U * Uᴴ = 1 := by
    rw [show U = piTensor (fun _ : Fin n => szBasis) from rfl, conjTranspose_piTensor, piTensor_mul]
    simp only [szBasis_unitary', piTensor_one]
  have he : H J n = Uᴴ * coupledHamiltonian model J n * U := by
    rw [coupledHamiltonian, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg ((J:ℂ) • ·) (conj_spin_ring hn).symm
  rw [he, charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

private theorem energy_eq {n : ℕ} (hn : n ≠ 1) (J : ℝ) (i : ℕ) :
    E J n i = physicalLevels model J n i := by
  have h : (hermitian J n).eigenvalues₀ = (coupled_isHermitian model J n).eigenvalues₀ := by
    rw [← List.ofFn_inj, ← (hermitian J n).sort_roots_charpoly_eq_eigenvalues₀,
      ← (coupled_isHermitian model J n).sort_roots_charpoly_eq_eigenvalues₀, same_roots hn]
  unfold E physicalLevels
  by_cases hi : i < 5^n
  · rw [dite_eq_left (by rw [card_config]; exact hi), dite_eq_left hi, h]
    rfl
  · rw [dite_eq_right (by rw [card_config]; exact hi), dite_eq_right hi]

private theorem energy_one {n : ℕ} (hn : n ≠ 1) :
    x n = levels model n 0 + n * Haldane.SpinTwo.K := by
  rw [x, energy_eq hn, physicalLevels_eq model (by norm_num : (0:ℝ) < 1), one_mul]
  rfl

private theorem trace_shift {n : ℕ} (hn : n ≠ 1) (t : ℝ) :
    F n t = Haldane.SpinTwo.shiftedTrace 1 (levels model) n t := by
  have h : H 1 n = magneticHamiltonian n := by
    rw [H, Complex.ofReal_one, one_smul]
    rfl
  rw [F, h, shiftedTrace_eq, ← magnetic_gibbs hn, gibbsTrace, smul_add, smul_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    CertifiedGaps.exp_smul_one, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
  rw [show -(t:ℂ) * ((n:ℂ) * K) = ((-t * (n*K) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  rfl

/-- Strict uniform gap of the full even periodic spin-two Heisenberg chain. -/
theorem periodic_gap {J : ℝ} (hJ : 0 < J)
    (heat : F 224 8 ≤ 67.3)
    (lo224 : -0.00132 ≤ x 224)
    (lo312 : -0.000261 ≤ x 312)
    (hi2496 : x 2496 ≤ 0) :
    J/6200 < sInf ((fun n => E J n 1 - E J n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}) := by
  rw [trace_shift (by decide : 224 ≠ 1)] at heat
  rw [energy_one (by decide : 224 ≠ 1)] at lo224
  rw [energy_one (by decide : 312 ≠ 1)] at lo312
  rw [energy_one (by decide : 2496 ≠ 1)] at hi2496
  have heq : Set.EqOn (fun n => E J n 1 - E J n 0)
      (fun n => physicalLevels model J n 1 - physicalLevels model J n 0)
      {n : ℕ | 4 ≤ n ∧ Even n} := by
    rintro n ⟨hn, _⟩
    simp only [energy_eq (by omega : n ≠ 1)]
  rw [heq.image_eq]
  exact Haldane.Model.periodic_gap hJ heat lo224 lo312 hi2496

end SpinTwoRing
