import CertifiedGaps.Ring.Hamiltonian
import Mathlib.Analysis.Matrix.Normed

/-!
# Exact decomposition of the heat trace into charge sectors

For a matrix with vanishing entries between different charges, restricting
a power to a single charge agrees with powering the restricted matrix.
Passing to the convergent exponential series gives the Gibbs trace identity,
including any empty charge sectors. No diagonalization of the blocks is needed.
-/

noncomputable section
namespace Haldane.Model

open Matrix NormedSpace CertifiedGaps

variable {ι κ : Type}

/-- Principal submatrix on a charge fiber. -/
def blockAt (H : Matrix ι ι ℂ) (q : ι → κ) (c : κ) :
    Matrix {i // q i = c} {i // q i = c} ℂ :=
  H.submatrix Subtype.val Subtype.val

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ]

theorem blockAt_pow (H : Matrix ι ι ℂ) (q : ι → κ)
    (h : ∀ i j, q i ≠ q j → H i j = 0) (c : κ) (n : ℕ) :
    blockAt (H ^ n) q c = (blockAt H q c) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, blockAt, submatrix_one _ Subtype.val_injective]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp only [blockAt, submatrix_apply, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun a => q a = c)
      (fun a => (H ^ n) i.val a * H a j.val)]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun a _ => ?_)
    have ha : q a.val ≠ q j.val := by rw [j.property]; exact a.property
    rw [h _ _ ha, mul_zero]

open scoped Matrix.Norms.Operator in
theorem blockAt_exp (H : Matrix ι ι ℂ) (q : ι → κ)
    (h : ∀ i j, q i ≠ q j → H i j = 0) (c : κ) :
    blockAt (exp H) q c = exp (blockAt H q c) := by
  let restriction : Matrix ι ι ℂ →+ Matrix {i // q i = c} {i // q i = c} ℂ :=
    { toFun := fun A => blockAt A q c
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hc : Continuous restriction :=
    continuous_id.matrix_submatrix Subtype.val Subtype.val
  have hs := (exp_series_hasSum_exp' (𝕂 := ℂ) H).map restriction hc
  change HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • blockAt (H ^ n) q c)
    (blockAt (exp H) q c) at hs
  simp_rw [blockAt_pow H q h c] at hs
  exact hs.unique (exp_series_hasSum_exp' (𝕂 := ℂ) _)

theorem gibbsTrace_blocks [Fintype κ] (H : Matrix ι ι ℂ) (q : ι → κ)
    (h : ∀ i j, q i ≠ q j → H i j = 0) (β : ℝ) :
    gibbsTrace H β = ∑ c, gibbsTrace (blockAt H q c) β := by
  have hz : ∀ i j, q i ≠ q j → ((-(β : ℂ)) • H) i j = 0 := by
    intro i j hij
    rw [Matrix.smul_apply, h i j hij, smul_zero]
  rw [gibbsTrace, Matrix.trace, ← Fintype.sum_fiberwise q, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (trace (blockAt (exp ((-(β : ℂ)) • H)) q c)).re = _
  rw [blockAt_exp _ q hz c]
  rfl

end Haldane.Model
