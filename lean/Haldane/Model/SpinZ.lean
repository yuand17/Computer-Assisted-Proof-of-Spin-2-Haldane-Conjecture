import Haldane.Model.Spin
import CertifiedGaps.Ring.Conjugation

/-!
# Spin two in the magnetic basis

The generators of the reflection-positive representation are identified here
with the usual five magnetic states. Checking the raising operator fixes the
relative phases, in addition to the eigenvalues of the longitudinal spin.
-/

noncomputable section
open Matrix CertifiedGaps
open scoped Kronecker
namespace Haldane.Model

private def u : ℂ := (Real.sqrt 2 : ℂ) / 2

private theorem star_u : starRingEnd ℂ u = u := by
  change star u = u
  simp [u]

private theorem u_sq : u ^ 2 = 1 / 2 := by
  rw [u, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sqrt_six : (Real.sqrt 6 : ℂ) = 2 * u * (Real.sqrt 3 : ℂ) := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Complex.ofReal_mul, u]
  ring

/-- Columns are the normalized eigenvectors in the order −2, −1, 0, 1, 2. -/
def szBasis : Matrix (Fin 5) (Fin 5) ℂ :=
  !![u, 0, 0, 0, u;
     -Complex.I * u, 0, 0, 0, Complex.I * u;
     0, u, 0, -u, 0;
     0, -Complex.I * u, 0, -Complex.I * u, 0;
     0, 0, 1, 0, 0]

def magneticZ : Matrix (Fin 5) (Fin 5) ℂ := diagonal ![-2, -1, 0, 1, 2]

/-- Entry at row m+1, column m is √(6 − m(m+1)). -/
def raising : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, 0;
     2, 0, 0, 0, 0;
     0, Real.sqrt 6, 0, 0, 0;
     0, 0, Real.sqrt 6, 0, 0;
     0, 0, 0, 2, 0]

set_option maxHeartbeats 1500000 in
theorem szBasis_unitary : szBasisᴴ * szBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, szBasis, star_u] <;>
    ring_nf <;> norm_num [Complex.I_sq, u_sq]

theorem szBasis_unitary' : szBasis * szBasisᴴ = 1 :=
  mul_eq_one_comm.mp szBasis_unitary

set_option maxHeartbeats 1500000 in
private theorem z_intertwines : S 2 * szBasis = szBasis * magneticZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magneticZ, Matrix.mul_apply, Fin.sum_univ_succ, szBasis, S, G] <;>
    ring_nf <;> simp [Complex.I_sq]

set_option maxHeartbeats 2500000 in
private theorem plus_intertwines :
    (S 0 + Complex.I • S 1) * szBasis = szBasis * raising := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, szBasis, S, G, raising, sqrt_six] <;>
    ring_nf <;> simp [Complex.I_sq, u_sq] <;> ring

theorem conj_z : szBasisᴴ * S 2 * szBasis = magneticZ := by
  rw [Matrix.mul_assoc, z_intertwines, ← Matrix.mul_assoc, szBasis_unitary, Matrix.one_mul]

theorem conj_plus :
    szBasisᴴ * (S 0 + Complex.I • S 1) * szBasis = raising := by
  rw [Matrix.mul_assoc, plus_intertwines, ← Matrix.mul_assoc, szBasis_unitary, Matrix.one_mul]

theorem conj_minus :
    szBasisᴴ * (S 0 - Complex.I • S 1) * szBasis = raisingᴴ := by
  rw [← conj_plus, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_add, conjTranspose_smul, (S_isHermitian 0).eq, (S_isHermitian 1).eq,
    Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg, Matrix.mul_assoc]

/-- The standard spin-two exchange in the magnetic basis. -/
def magneticExchange : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ :=
  magneticZ ⊗ₖ magneticZ + (1/2 : ℂ) •
    (raising ⊗ₖ raisingᴴ + raisingᴴ ⊗ₖ raising)

private theorem transverse (X Y : Matrix (Fin 5) (Fin 5) ℂ) :
    X ⊗ₖ X + Y ⊗ₖ Y = (1/2 : ℂ) •
      ((X + Complex.I • Y) ⊗ₖ (X - Complex.I • Y) +
       (X - Complex.I • Y) ⊗ₖ (X + Complex.I • Y)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    kroneckerMap_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem conj_axis (α : Fin 3) :
    (szBasis ⊗ₖ szBasis)ᴴ * (S α ⊗ₖ S α) * (szBasis ⊗ₖ szBasis) =
      (szBasisᴴ * S α * szBasis) ⊗ₖ (szBasisᴴ * S α * szBasis) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

theorem conj_transverse :
    (szBasis ⊗ₖ szBasis)ᴴ * (S 0 ⊗ₖ S 0 + S 1 ⊗ₖ S 1) * (szBasis ⊗ₖ szBasis) =
      (1/2 : ℂ) • (raising ⊗ₖ raisingᴴ + raisingᴴ ⊗ₖ raising) := by
  rw [Matrix.mul_add, Matrix.add_mul, conj_axis, conj_axis, transverse, ← conj_minus, ← conj_plus]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

theorem conj_exchange :
    (szBasis ⊗ₖ szBasis)ᴴ * exchange * (szBasis ⊗ₖ szBasis) = magneticExchange := by
  rw [exchange, Fin.sum_univ_three, Matrix.mul_add, Matrix.add_mul, conj_transverse, conj_axis,
    conj_z, add_comm, magneticExchange]

theorem magneticExchange_isHermitian : magneticExchange.IsHermitian := by
  rw [← conj_exchange]
  exact isHermitian_conjTranspose_mul_mul _ exchange_isHermitian

/-- The conventional periodic Heisenberg matrix built from magnetic states. -/
def magneticHamiltonian (L : ℕ) : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ :=
  ringHamiltonian magneticExchange L

theorem magneticHamiltonian_isHermitian (L : ℕ) : (magneticHamiltonian L).IsHermitian :=
  ringHamiltonian_isHermitian magneticExchange_isHermitian L

/-- The same local change of basis at all L sites, including the closing bond. -/
theorem conj_spin_ring {L : ℕ} (hL : L ≠ 1) :
    (piTensor fun _ : Fin L ↦ szBasis)ᴴ * model.hamiltonian L *
      (piTensor fun _ : Fin L ↦ szBasis) = magneticHamiltonian L := by
  rw [hamiltonian_eq, conj_ringHamiltonian szBasis szBasis_unitary hL,
    conj_exchange, magneticHamiltonian]

/-- Equality of the ordered spectra, with multiplicity. -/
theorem magnetic_spectrum {L : ℕ} (hL : L ≠ 1) :
    (magneticHamiltonian_isHermitian L).eigenvalues = model.spectrum L := by
  apply model.eigenvalues_eq_spectrum (fun _ ↦ szBasisᴴ)
  · intro i
    rw [conjTranspose_conjTranspose, szBasis_unitary]
  · have h := (conj_spin_ring hL).symm
    rw [conjTranspose_piTensor] at h
    simpa only [conjTranspose_conjTranspose] using h

theorem magnetic_gibbs {L : ℕ} (hL : L ≠ 1) (β : ℝ) :
    gibbsTrace (magneticHamiltonian L) β = model.partitionFunction L β := by
  rw [model.partitionFunction_eq_gibbsTrace, hamiltonian_eq]
  exact gibbsTrace_ringHamiltonian_conj szBasis szBasis_unitary hL conj_exchange β

end Haldane.Model
