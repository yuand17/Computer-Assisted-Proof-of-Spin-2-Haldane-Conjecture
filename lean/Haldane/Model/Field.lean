import Haldane.Model.FieldReflect
import Haldane.Model.FieldCost
import Haldane.Model.Levels
import CertifiedGaps.Ring.Variational

/-!
# The finite-ring field bound for the spin-two Hamiltonian

At any even length at least four, the bottom of the field-free Hamiltonian
bounds the completed-square form for every real bond field. Constant fields
then give the charge-sector energy penalty 2m²/n.
-/
namespace Haldane.Model.Field
open Matrix CertifiedGaps

variable {n : ℕ}

theorem weight_nonneg (v : State n) : 0 ≤ weight v := by
  rw [weight_sum]
  exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

theorem weight_pos {v : State n} (hv : v ≠ 0) : 0 < weight v := by
  rw [weight_sum]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  refine lt_of_lt_of_le (Complex.normSq_pos.mpr hi) ?_
  exact Finset.single_le_sum (f := fun j => Complex.normSq (v j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem zero_field (hn : RingSize n) (v : State n) :
    (2 * levels model n 0 + 12 * n) * weight v ≤ cost 0 v := by
  have hv : levels model n 0 * weight v ≤
      (star v ⬝ᵥ ((model.hamiltonian n) *ᵥ v)).re := by
    by_contra! h
    obtain ⟨i,hi⟩ := exists_eigenvalue_lt_of_re_dotProduct_lt
      (model.hamiltonian_isHermitian n) v h
    exact (ground_le model n i).not_gt hi
  have hn' : 2 ≤ n := (by norm_num : 2 ≤ (4:ℕ)).trans hn.1
  change _ ≤ cost (fun _ => 0) v
  rw [constant_cost hn']
  linarith only [hv]

theorem all_fields (hn : RingSize n) (b : Fin n → ℝ) (v : State n) (hv : v ≠ 0) :
    (2 * levels model n 0 + 12 * n) * weight v ≤ cost b v := by
  refine of_reflection weight cost ?_ (reflect hn) _ (zero_field hn) b v (weight_pos hv)
  intro f w
  unfold cost segment
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _

/-- A simultaneous eigenvector at energy e and magnetization m costs at
least 2m²/L relative to the full ground level. -/
theorem energy_bound (L : ℕ) (hL : RingSize L) (e m : ℝ) (v : (Fin L → Fin 5) → ℂ)
    (hv : v ≠ 0) (he : (model.hamiltonian L) *ᵥ v = (e : ℂ) • v)
    (hm : totalSpin L 2 *ᵥ v = (m : ℂ) • v) :
    levels model L 0 + 2*m^2/L ≤ e := by
  have hn : 2 ≤ L := (by norm_num : 2 ≤ (4:ℕ)).trans hL.1
  have h := all_fields hL (fun _ => 2*m/L) v hv
  rw [constant_cost hn, he, hm, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  have hL' := hL.pos
  have hc : (L:ℝ) * (2*m/L)^2 - 4*(2*m/L)*m = -4*m^2/L := by
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (weight_pos hv)
  change _ ≤ 2 * (e * weight v) + _ - 4 * (2*m/L) * (m * weight v) at h
  simp only [div_eq_mul_inv] at h hc ⊢
  have hw := congrArg (fun t => t * weight v) hc
  linarith only [h, hw]

end Haldane.Model.Field
