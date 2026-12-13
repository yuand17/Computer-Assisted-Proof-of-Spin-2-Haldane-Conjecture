import Haldane.Model.Levels
import Haldane.Model.Spin

/-!
# Variational estimate outside the ground space

In the unitary eigenbasis the orthogonality condition deletes rank zero.
All remaining terms are bounded by the energy at rank one, even if several
eigenvectors have that energy. No normalization of the trial is required.
-/
namespace Haldane.Model
open Matrix

theorem excited_rayleigh {n : ℕ} (hn : RingSize n) (v : (Fin n → Fin 5) → ℂ)
    (hv : ∀ g : (Fin n → Fin 5) → ℂ, model.hamiltonian n *ᵥ g =
      (levels model n 0 : ℂ) • g → star g ⬝ᵥ v = 0) :
    levels model n 1 * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (model.hamiltonian n *ᵥ v)).re := by
  let h := model.hamiltonian_isHermitian n
  let U : Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ := h.eigenvectorUnitary
  let c := Uᴴ *ᵥ v
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hc (x : (Fin n → Fin 5) → ℂ) : star v ⬝ᵥ x = star c ⬝ᵥ (Uᴴ *ᵥ x) := by
    unfold c
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
      hU, one_mulVec]
  have hd : Uᴴ *ᵥ (model.hamiltonian n *ᵥ v) =
      diagonal (fun i ↦ (h.eigenvalues i : ℂ)) *ᵥ c := by
    have hs : model.hamiltonian n = U * diagonal (fun i ↦ (h.eigenvalues i : ℂ)) * Uᴴ := by
      conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
    conv_lhs => rw [hs, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, hu, one_mulVec]
  rw [hc v, hc (model.hamiltonian n *ᵥ v), hd]
  change levels model n 1 * (star c ⬝ᵥ c).re ≤ _
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨k, rfl⟩ := (levelIndex n).surjective i
  have he : h.eigenvalues (levelIndex n k) = levels model n k.val :=
    (levels_index model n k).symm
  by_cases hk : k.val = 0
  · have hc0 : c (levelIndex n k) = 0 := by
      apply hv ⇑(h.eigenvectorBasis (levelIndex n k))
      rw [h.mulVec_eigenvectorBasis, he, hk, Complex.coe_smul]
    simp [hc0]
  rw [mul_left_comm, Complex.re_ofReal_mul, he]
  apply mul_le_mul_of_nonneg_right (levels_leastExcited model hn (by omega) k.isLt)
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

end Haldane.Model
