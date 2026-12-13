import Haldane
import Haldane.Model.Upper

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

/-- The three finite inequalities use unit exchange and this per-site shift. -/
def K : ℝ := 4.761248216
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
    (heat : F 296 (23/4) ≤ 4800)
    (lo296 : -1/4440 ≤ x 296)
    (hi4736 : x 4736 ≤ 0) :
    J/120000 < sInf ((fun n => E J n 1 - E J n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}) := by
  rw [trace_shift (by decide : 296 ≠ 1)] at heat
  rw [energy_one (by decide : 296 ≠ 1)] at lo296
  rw [energy_one (by decide : 4736 ≠ 1)] at hi4736
  have heq : Set.EqOn (fun n => E J n 1 - E J n 0)
      (fun n => physicalLevels model J n 1 - physicalLevels model J n 0)
      {n : ℕ | 4 ≤ n ∧ Even n} := by
    rintro n ⟨hn, _⟩
    simp only [energy_eq (by omega : n ≠ 1)]
  rw [heq.image_eq]
  exact Haldane.Model.periodic_gap hJ heat lo296 hi4736

/-- Finite-size bounds without any numerical hypothesis. The upper bound is
a local variational estimate in the full Hilbert space. -/
theorem size_bounds {J : ℝ} (hJ : 0 < J) {n : ℕ} (hn : 4 ≤ n ∧ Even n) :
    0 ≤ E J n 1 - E J n 0 ∧ E J n 1 - E J n 0 ≤ 2*J := by
  have hn1 : n ≠ 1 := by have := hn.1; omega
  rw [energy_eq hn1, energy_eq hn1, physicalLevels_eq model hJ, physicalLevels_eq model hJ,
    ← mul_sub, mul_comm 2 J]
  exact ⟨mul_nonneg hJ.le ((by positivity : (0:ℝ) ≤ 2*1/n).trans (physical_order.floor hn)),
    mul_le_mul_of_nonneg_left (gap_upper hn) hJ.le⟩

/-- Direct witness for the eventually uniform formulation. It already
works from the first admissible even ring. -/
theorem uniform_even {J : ℝ} (hJ : 0 < J)
    (heat : F 296 (23/4) ≤ 4800)
    (lo296 : -1/4440 ≤ x 296)
    (hi4736 : x 4736 ≤ 0) :
    ∃ c : ℝ, J/120000 < c ∧ ∀ n : ℕ, 4 ≤ n → Even n → c ≤ E J n 1 - E J n 0 := by
  have hb : BddBelow ((fun n => E J n 1 - E J n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact (size_bounds hJ hn).1
  refine ⟨_, periodic_gap hJ heat lo296 hi4736, ?_⟩
  exact fun n hn he => csInf_le hb ⟨n, ⟨hn, he⟩, rfl⟩

/-- One lower bound strictly above the target works at all even lengths.
It also bounds the real liminf. No convergence is assumed. -/
theorem even_liminf {J : ℝ} (hJ : 0 < J)
    (heat : F 296 (23/4) ≤ 4800)
    (lo296 : -1/4440 ≤ x 296)
    (hi4736 : x 4736 ≤ 0) :
    let Δ := Filter.liminf (fun k : ℕ => E J (2*k+4) 1 - E J (2*k+4) 0) Filter.atTop
    J/120000 < Δ ∧ Δ ≤ 2*J := by
  obtain ⟨c, hc, h⟩ := uniform_even hJ heat lo296 hi4736
  let f := fun k : ℕ => E J (2*k+4) 1 - E J (2*k+4) 0
  have lengths (k : ℕ) : 4 ≤ 2*k+4 ∧ Even (2*k+4) :=
    ⟨by omega, (even_two_mul k).add (by decide)⟩
  have lo (k : ℕ) : c ≤ f k := h _ (lengths k).1 (lengths k).2
  have hi (k : ℕ) : f k ≤ 2*J := (size_bounds hJ (lengths k)).2
  refine ⟨hc.trans_le ?_, ?_⟩
  · exact Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le _ hi)
      (Filter.Eventually.of_forall lo)
  · exact Filter.liminf_le_of_frequently_le (Filter.Eventually.of_forall hi).frequently
      ⟨c, Filter.eventually_map.mpr (Filter.Eventually.of_forall lo)⟩

end SpinTwoRing
