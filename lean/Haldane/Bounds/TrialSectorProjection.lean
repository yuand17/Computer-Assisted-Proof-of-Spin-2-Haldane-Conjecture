import Mathlib.Analysis.Matrix.Spectrum

/-!
# Selecting a charge from an energy eigenvector

A diagonal integer-valued charge commuting with the Hamiltonian separates
the matrix into blocks. Restricting an energy eigenvector to a nonvanishing
block therefore preserves its energy, including at degenerate eigenvalues.
-/

namespace Haldane.Bounds

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Commutation with a diagonal matrix implies that all nonzero entries
preserve the charge. -/
theorem charge_preserved (H Z : Matrix ι ι ℂ) (q : ι → ℤ)
    (hZ : Z = diagonal (fun i ↦ (q i : ℂ))) (hHZ : H * Z = Z * H)
    {i j : ι} (hij : H i j ≠ 0) : q j = q i := by
  rw [hZ] at hHZ
  have he := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hHZ
  simp only [mul_diagonal, diagonal_mul] at he
  apply Int.cast_injective (α := ℂ)
  apply mul_left_cancel₀ hij
  rw [he, mul_comm]

/-- Project onto the charge of any one nonzero component. -/
theorem ladder_projection (H Z : Matrix ι ι ℂ) (q : ι → ℤ)
    (hZ : Z = diagonal (fun i ↦ (q i : ℂ))) (hHZ : H * Z = Z * H)
    (e : ℂ) (v : ι → ℂ) (hv : v ≠ 0) (he : H *ᵥ v = e • v) :
    ∃ (m : ℤ) (w : ι → ℂ), w ≠ 0 ∧ H *ᵥ w = e • w ∧ Z *ᵥ w = (m : ℂ) • w := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  let w : ι → ℂ := fun i ↦ if q i = q k then v i else 0
  refine ⟨q k, w, ?_, ?_, ?_⟩
  · intro h
    exact hk (by simpa only [w, ite_eq_left rfl] using congrFun h k)
  · funext i
    have hterm (j : ι) :
        H i j * w j = if q i = q k then H i j * v j else 0 := by
      by_cases hij : H i j = 0
      · simp [hij]
      · simp only [w, charge_preserved H Z q hZ hHZ hij, mul_ite, mul_zero]
    change (∑ j, H i j * w j) = e * w i
    simp only [hterm]
    by_cases hi : q i = q k
    · simp only [w, ite_eq_left hi]
      exact congrFun he i
    · simp [w, hi]
  · funext i
    rw [hZ, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : q i = q k
    · rw [hi]
    · simp [w, hi]

/-- A zero-charge vector vanishes off the neutral sector. -/
theorem ladder_support (Z : Matrix ι ι ℂ) (q : ι → ℤ)
    (hZ : Z = diagonal (fun i ↦ (q i : ℂ))) (w : ι → ℂ) (hw : Z *ᵥ w = 0) :
    ∀ i, q i ≠ 0 → w i = 0 := by
  intro i hi
  have hc := congrFun hw i
  rw [hZ, mulVec_diagonal, Pi.zero_apply] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hi)

end Haldane.Bounds
