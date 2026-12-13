import Haldane.Model.MinorStrands

/-! The projected signed heat kernel, with its external strand coordinates.
This definition does not require a particular choice of the sublattice. -/
noncomputable section
namespace Haldane.Model.Minor
open Matrix NormedSpace

def kernel (L r : ℕ) (sign : (Fin L → Fin 5) → ℝ) :
    Matrix (Finset (Strands L)) (Finset (Strands L)) ℂ :=
  Matrix.of fun s t =>
    (((sign (project s) * normalize s) * (sign (project t) * normalize t) : ℝ) : ℂ) *
      exp ((-(r : ℂ)) • magneticHamiltonian L) (project s) (project t)

variable {L : ℕ}

/-- The entrywise formula agrees with applying the sign change on both
sides and embedding the magnetic basis into symmetric strands. -/
theorem kernel_eq (r : ℕ) (sign : (Fin L → Fin 5) → ℝ) :
    kernel L r sign =
      (embedding L).map Complex.ofReal *
        (diagonal (fun σ => (sign σ : ℂ)) * exp ((-(r : ℂ)) • magneticHamiltonian L) *
          diagonal (fun σ => (sign σ : ℂ))) *
        ((embedding L).map Complex.ofReal)ᵀ := by
  ext s t
  simp only [Matrix.mul_apply, transpose_apply, map_apply, embedding, of_apply,
    apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, diagonal_apply, kernel]
  push_cast
  ring

theorem kernel_off (hL : 2 ≤ L) (r : ℕ) (sign : (Fin L → Fin 5) → ℝ)
    (s t : Finset (Strands L)) (hne : s.card ≠ t.card) :
    kernel L r sign s t = 0 := by
  have hcomm := ((commutes_magnetization hL).smul_left (-(r : ℂ))).exp_left.eq
  have he := congrArg (fun M => M (project s) (project t)) hcomm
  rw [mul_diagonal, diagonal_mul, mul_comm (magnetization _ : ℂ)] at he
  have hdiff : (magnetization (project t) : ℂ) ≠ (magnetization (project s) : ℂ) := by
    exact_mod_cast (show magnetization (project t) ≠ magnetization (project s) by
      simp only [magnetization, occupation_project]
      omega)
  unfold kernel
  rw [Matrix.of_apply]
  apply mul_eq_zero_of_right
  by_contra hnz
  exact hdiff (mul_left_cancel₀ hnz he)

theorem heat_restrict (hL : 2 ≤ L) (r : ℕ) (q : Fin (4*L+1))
    (x y : Sector L q) :
    exp ((-(r : ℂ)) • magneticHamiltonian L) x.val y.val =
      exp ((-(r : ℂ)) • magneticBlock L q) x y := by
  have off (a b : Fin L → Fin 5) (h : occupation a ≠ occupation b) :
      ((-(r:ℂ)) • magneticHamiltonian L) a b = 0 := by
    rw [Matrix.smul_apply, magneticHamiltonian_off hL a b h, smul_zero]
  exact congrArg (fun M => M x y) (blockAt_exp _ occupation off q)

end Haldane.Model.Minor
