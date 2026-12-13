import Haldane.Model.StableEmbedding
import Haldane.Model.StrandGate

/-!
# Stability of the Euler slice

The local Euler factor has exactly the same ratio of identity to singlet
coefficients as a positive-time heat gate. This permits Euler product
limits without assuming that a general linearization preserves stability.
-/
noncomputable section
namespace Haldane.Stable
open Haldane.Model.Minor

private theorem pair_heat_map (u : ℝ) :
    ((heat u).map Complex.ofReal) = (Real.exp (-u/4) : ℂ) •
      (1 + (((Real.exp u - 1)/2 : ℝ) : ℂ) • singlet.map Complex.ofRealHom) := by
  rw [heat_eq]
  ext S T
  by_cases h : S = T <;> simp [h, mul_add]

theorem euler_as_heat {t : ℝ} (ht : 0 ≤ t) (ht4 : t < 4) :
    ∃ u : ℝ, 0 ≤ u ∧ ∃ z : ℂ,
      1 + (t : ℂ) • (-hPair) = z • ((heat u).map Complex.ofReal) := by
  let b := 1 - t/4
  have hb : 0 < b := by unfold b; linarith
  let u := Real.log (1 + t/b)
  have hu : 0 ≤ u := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ht hb.le))
  have hu' : Real.exp u = 1 + t/b := Real.exp_log (by positivity)
  refine ⟨u, hu, (b : ℂ) / Real.exp (-u/4), ?_⟩
  rw [pair_heat_map, smul_smul,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    hu', add_sub_cancel_left, smul_add, smul_smul]
  have hc : (b : ℂ) * (((t / b) / 2 : ℝ) : ℂ) = (t : ℂ) / 2 := by
    have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
    push_cast
    field_simp
  rw [hc, hPair]
  unfold b
  push_cast
  module

theorem stable_embedded_euler {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (h : i ≠ j) {t : ℝ} (ht : 0 ≤ t) (ht4 : t < 4) :
    IsStable (1 + (t : ℂ) • (-embedPair i j hPair)) := by
  obtain ⟨u, hu, z, he⟩ := euler_as_heat ht ht4
  have hmap := congrArg (embedPairHom h) he
  rw [map_add, map_one, map_smul, map_neg, map_smul] at hmap
  change IsStable (1 + (t : ℂ) • (-embedPairHom h hPair))
  rw [hmap]
  exact (stable_embedPair h _ (heat_symbol_ne_zero hu)).smul z

end Haldane.Stable
