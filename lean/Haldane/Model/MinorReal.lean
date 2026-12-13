import Haldane.Model.SpinComparison
import Haldane.Model.MinorSpectral

/-!
# Real heat expansion in the magnetic sectors

Every hopping coefficient of the magnetic Hamiltonian is real. Working
over the reals therefore preserves all eigenvalues and gives ordinary
squares in the two-row minor expansion.
-/
noncomputable section
namespace Haldane.Model.Minor
open Matrix NormedSpace CertifiedGaps

private theorem real_Z (a b : Fin 5) : star (magneticZ a b) = magneticZ a b := by
  fin_cases a <;> fin_cases b <;> simp [magneticZ]

private theorem real_raising (a b : Fin 5) : star (raising a b) = raising a b := by
  fin_cases a <;> fin_cases b <;> simp [raising]

theorem real_exchange (a b c d : Fin 5) :
    star (magneticExchange (a,b) (c,d)) = magneticExchange (a,b) (c,d) := by
  simp only [magneticExchange, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    conjTranspose_apply, star_add, star_mul', real_Z, real_raising]
  simp

theorem real_H (L : ℕ) (x y : Fin L → Fin 5) :
    star (magneticHamiltonian L x y) = magneticHamiltonian L x y := by
  simp only [magneticHamiltonian, ringHamiltonian, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bondOp, of_apply]
  split
  · exact real_exchange _ _ _ _
  · exact star_zero _

variable (L : ℕ) (q : Fin (4 * L + 1))

theorem real_block_eq :
    ((magneticBlock L q).map Complex.re).map Complex.ofReal = magneticBlock L q := by
  ext x y : 1
  apply Complex.ext
  · exact Complex.ofReal_re _
  · have h : star (magneticBlock L q x y) = magneticBlock L q x y := real_H L x.val y.val
    exact (Complex.ofReal_im _).trans (Complex.conj_eq_iff_im.mp h).symm

theorem real_block_hermitian :
    ((magneticBlock L q).map Complex.re).IsHermitian :=
  (magneticBlock_isHermitian L q).map _ (by intro x; simp)

theorem real_block_eigenvalues₀ (hA : ((magneticBlock L q).map Complex.re).IsHermitian) :
    hA.eigenvalues₀ = (magneticBlock_isHermitian L q).eigenvalues₀ := by
  rw [← complex_eigenvalues hA, ← List.ofFn_inj,
    ← (complex_hermitian hA).sort_roots_charpoly_eq_eigenvalues₀,
    ← (magneticBlock_isHermitian L q).sort_roots_charpoly_eq_eigenvalues₀, real_block_eq]

theorem real_block_eigenvalues (hA : ((magneticBlock L q).map Complex.re).IsHermitian) :
    hA.eigenvalues = (magneticBlock_isHermitian L q).eigenvalues := by
  unfold IsHermitian.eigenvalues
  rw [real_block_eigenvalues₀]

theorem real_block_min (L : ℕ) (_hL : 2 ≤ L) (q : Fin (4*L+1))
    (hA : ((magneticBlock L q).map Complex.re).IsHermitian) (i : Sector L q) :
    blockBottom L q ≤ hA.eigenvalues i := by
  rw [real_block_eigenvalues L q hA]
  exact blockBottom_le L q ((magneticBlock_isHermitian L q).eigenvalues_mem_spectrum_real i)

open scoped Matrix.Norms.Operator in
theorem exp_real_map {α : Type} [Fintype α] [DecidableEq α] (H : Matrix α α ℝ) :
    exp (H.map Complex.ofReal) = (exp H).map Complex.ofReal := by
  have h : Continuous (Complex.ofRealHom.mapMatrix : Matrix α α ℝ → Matrix α α ℂ) :=
    continuous_matrix (fun x y =>
      Complex.continuous_ofReal.comp (continuous_apply_apply x y))
  exact (NormedSpace.map_exp _ h H).symm

theorem real_block_heat_entry (r : ℕ) (x y : Sector L q) :
    exp ((-(r : ℂ)) • magneticBlock L q) x y =
      ((∑ i, Real.exp (-(magneticBlock_isHermitian L q).eigenvalues₀ i) ^ r *
        orth (real_block_hermitian L q) x i * orth (real_block_hermitian L q) y i : ℝ) : ℂ) := by
  have h : (-(r : ℂ)) • magneticBlock L q =
      ((-(r : ℝ)) • (magneticBlock L q).map Complex.re).map Complex.ofReal := by
    ext x y : 1
    have he := congrArg (fun M => M x y) (real_block_eq L q)
    simp only [map_apply] at he
    simp only [Matrix.smul_apply, smul_eq_mul, map_apply, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_natCast, he]
  rw [h, exp_real_map, map_apply, heat_entry (real_block_hermitian L q),
    real_block_eigenvalues₀]

end Haldane.Model.Minor
