import Haldane.Model.SpinSinglet
import Haldane.Model.Orthogonal
import Haldane.Model.LocalSum

/-!
# A finite upper bound from local spin trials

This argument needs no numerical input. It makes the real-valued liminf
well defined. Only the lower bound uses the propagation certificate.
-/
noncomputable section
namespace Haldane.Model
open Matrix CertifiedGaps

variable {n : ℕ}
private abbrev State (n : ℕ) := (Fin n → Fin 5) → ℂ
private abbrev Op (n : ℕ) := Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ

private def mean (v : State n) (A : Op n) := (star v ⬝ᵥ (A *ᵥ v)).re

private theorem mean_sum {ι : Type} [Fintype ι] (v : State n) (A : ι → Op n) :
    (∑ i, mean v (A i)) = mean v (∑ i, A i) := by
  simp only [mean, sum_mulVec, dotProduct_sum, Complex.re_sum]

private theorem ground_vector (n : ℕ) :
    ∃ v : State n, v ≠ 0 ∧ model.hamiltonian n *ᵥ v = (levels model n 0 : ℂ) • v := by
  obtain ⟨i, hi⟩ := ground_attained model n
  let h := model.hamiltonian_isHermitian n
  refine ⟨⇑(h.eigenvectorBasis i), (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i), ?_⟩
  rw [← hi, h.mulVec_eigenvectorBasis, Complex.coe_smul]
  rfl

private theorem trial_energy (hn : Haldane.RingSize n) (v : State n)
    (he : model.hamiltonian n *ᵥ v = (levels model n 0 : ℂ) • v)
    (j : Fin n) (a : Fin 3) :
    levels model n 1 * mean v (siteOp j (S a) * siteOp j (S a)) ≤
      mean v (siteOp j (S a) * model.hamiltonian n * siteOp j (S a)) := by
  have h := excited_rayleigh hn _ (local_orthogonal hn j a v he)
  rw [star_mulVec, (siteOp_isHermitian j (S_isHermitian a)).eq, ← dotProduct_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec] at h
  simpa only [mean, Matrix.mul_assoc] using h

/-- Summing over all sites and spin directions avoids symmetry assumptions
on the reduced state at any chosen site. -/
theorem spin_trial_bound (hn : RingSize n) :
    (3 * (n : ℝ)) * (levels model n 1 - levels model n 0) ≤ -levels model n 0 := by
  have hn2 : 2 ≤ n := by have := hn.1; omega
  obtain ⟨v, hv, he⟩ := ground_vector n
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun a _ => trial_energy hn v he j a
  simp only [← Finset.mul_sum, mean_sum, sum_local_norms, sum_local_sandwich hn2] at h
  have h0 : (6*(n:ℂ)) = ((6*(n:ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have h1 : (6*(n:ℂ)-2) = ((6*(n:ℝ)-2 : ℝ) : ℂ) := by push_cast; rfl
  rw [mean, mean, h1, h0, smul_mulVec, smul_mulVec, one_mulVec, he,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  apply le_of_mul_le_mul_right _ (Field.weight_pos hv)
  unfold Field.weight
  linarith only [h]

/-- The elementary bound from positivity of the bond squares, with no
energy certificate. -/
theorem exchange_floor (hn : RingSize n) : -(6 * (n:ℝ)) ≤ levels model n 0 := by
  have hn2 : 2 ≤ n := by have := hn.1; omega
  obtain ⟨v, hv, he⟩ := ground_vector n
  have h : 0 ≤ Field.cost (fun _ => 0) v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Field.weight_nonneg _
  rw [Field.constant_cost hn2, he, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
  apply le_of_mul_le_mul_right _ (Field.weight_pos hv)
  unfold Field.weight at h ⊢
  linarith only [h]

theorem gap_upper (hn : RingSize n) :
    levels model n 1 - levels model n 0 ≤ 2 := by
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 3) hn.pos)
  linarith only [spin_trial_bound hn, exchange_floor hn]

end Haldane.Model
