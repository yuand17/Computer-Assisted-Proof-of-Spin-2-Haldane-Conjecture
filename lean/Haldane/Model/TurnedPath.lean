import Haldane.Model.TimeGate
import Haldane.Model.TurnedPathExp

/-!
# The positive paths of a signed two-site heat gate

Subtracting the exchange from 4I gives a matrix with nonnegative entries.
Its off-diagonal transitions transfer one unit from one site to the other.
The fixed-total-occupation graph is a line, including the two singleton
sectors. The zero-th matrix power handles a path of length zero.
-/

noncomputable section
namespace Haldane.Model
open Matrix NormedSpace
open scoped Kronecker

private abbrev DigitPair := Fin 5 × Fin 5
private def shiftedGate : Matrix DigitPair DigitPair ℝ :=
  (4 : ℝ) • (1 : Matrix DigitPair DigitPair ℝ) - signedExchange

private theorem ladder_support (a b : Fin 5) :
    0 ≤ realRaise a b ∧ (0 < realRaise a b ↔ a.val = b.val + 1) := by
  have h6 : 0 < Real.sqrt 6 := by positivity
  fin_cases a <;> fin_cases b <;>
    norm_num [realRaise, raising, h6, h6.le]

private theorem ladder_zero {a b : Fin 5} (h : a.val ≠ b.val + 1) :
    realRaise a b = 0 := by
  have hs := ladder_support a b
  exact (not_lt.mp (mt hs.2.mp h)).antisymm hs.1

private def diagonalPart (x y : DigitPair) : ℝ :=
  4 * (1 : Matrix DigitPair DigitPair ℝ) x y - realZ x.1 y.1 * realZ x.2 y.2

private theorem diagonalPart_off {x y : DigitPair} (h : x ≠ y) :
    diagonalPart x y = 0 := by
  rw [diagonalPart, Matrix.one_apply, ite_eq_right h]
  by_cases ha : x.1 = y.1
  · have hb : x.2 ≠ y.2 := fun h' => h (Prod.ext ha h')
    simp [realZ, magneticZ, hb]
  · simp [realZ, magneticZ, ha]

private theorem diagonalPart_nonneg (x y : DigitPair) : 0 ≤ diagonalPart x y := by
  by_cases h : x = y
  · subst y
    have hZ (a : Fin 5) : |realZ a a| ≤ 2 := by
      fin_cases a <;> norm_num [realZ, magneticZ]
    rw [diagonalPart, Matrix.one_apply, ite_eq_left rfl, mul_one, sub_nonneg]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (hZ _) (hZ _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · exact (diagonalPart_off h).ge

private theorem shifted_entry (x y : DigitPair) :
    shiftedGate x y = diagonalPart x y +
      (1/2 : ℝ) * (realRaise x.1 y.1 * realRaise y.2 x.2 +
                   realRaise y.1 x.1 * realRaise x.2 y.2) := by
  simp only [shiftedGate, signedExchange, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, kroneckerMap_apply, transpose_apply, diagonalPart]
  ring

private theorem shifted_nonneg (x y : DigitPair) : 0 ≤ shiftedGate x y := by
  rw [shifted_entry]
  exact add_nonneg (diagonalPart_nonneg x y) (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (ladder_support _ _).1 (ladder_support _ _).1)
      (mul_nonneg (ladder_support _ _).1 (ladder_support _ _).1)))

private theorem shifted_adj {x y : DigitPair}
    (h : (x.1.val = y.1.val + 1 ∧ y.2.val = x.2.val + 1) ∨
         (y.1.val = x.1.val + 1 ∧ x.2.val = y.2.val + 1)) :
    0 < shiftedGate x y := by
  rw [shifted_entry]
  refine add_pos_of_nonneg_of_pos (diagonalPart_nonneg x y) (mul_pos (by norm_num) ?_)
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact add_pos_of_pos_of_nonneg
      (mul_pos ((ladder_support _ _).2.mpr ha) ((ladder_support _ _).2.mpr hb))
      (mul_nonneg (ladder_support _ _).1 (ladder_support _ _).1)
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (ladder_support _ _).1 (ladder_support _ _).1)
      (mul_pos ((ladder_support _ _).2.mpr ha) ((ladder_support _ _).2.mpr hb))

private theorem shifted_zero {x y : DigitPair}
    (h : x.1.val + x.2.val ≠ y.1.val + y.2.val) : shiftedGate x y = 0 := by
  have hn : x ≠ y := by rintro rfl; exact h rfl
  have hj : realRaise x.1 y.1 * realRaise y.2 x.2 = 0 := by
    by_cases ha : x.1.val = y.1.val+1
    · rw [ladder_zero (by omega : y.2.val ≠ x.2.val+1), mul_zero]
    · rw [ladder_zero ha, zero_mul]
  have hk : realRaise y.1 x.1 * realRaise x.2 y.2 = 0 := by
    by_cases ha : y.1.val = x.1.val+1
    · rw [ladder_zero (by omega : x.2.val ≠ y.2.val+1), mul_zero]
    · rw [ladder_zero ha, zero_mul]
  rw [shifted_entry, diagonalPart_off hn, hj, hk, zero_add, zero_add, mul_zero]

private theorem shifted_pow_zero {x y : DigitPair}
    (h : x.1.val + x.2.val ≠ y.1.val + y.2.val) (k : ℕ) :
    (shiftedGate ^ k) x y = 0 := by
  induction k generalizing x with
  | zero =>
    have hn : x ≠ y := by rintro rfl; exact h rfl
    rw [pow_zero, Matrix.one_apply, ite_eq_right hn]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : x.1.val+x.2.val = z.1.val+z.2.val
    · rw [ih (x := z) (by omega), mul_zero]
    · rw [shifted_zero hz, zero_mul]

private theorem shifted_step {x z y : DigitPair} {k : ℕ}
    (h : 0 < shiftedGate x z) (hk : 0 < (shiftedGate^k) z y) :
    0 < (shiftedGate^(k+1)) x y := by
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun i _ => mul_nonneg (shifted_nonneg x i) (pow_entry_nonneg shifted_nonneg k i y))
    ⟨z, Finset.mem_univ z, mul_pos h hk⟩

private theorem shifted_path {x y : DigitPair} (h : x.1.val + x.2.val = y.1.val + y.2.val) :
    ∃ k : ℕ, 0 < (shiftedGate^k) x y := by
  have go (r : ℕ) (a : DigitPair) (ha : a.1.val + a.2.val = y.1.val + y.2.val)
      (hr : a.1.val - y.1.val + (y.1.val - a.1.val) ≤ r) :
      ∃ k : ℕ, 0 < (shiftedGate^k) a y := by
    induction r generalizing a with
    | zero =>
      have he : a = y := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      exact ⟨0, by simp [he]⟩
    | succ r ih =>
      rcases lt_trichotomy a.1.val y.1.val with hl | he | hg
      · let z : DigitPair := (⟨a.1.val+1, by omega⟩, ⟨a.2.val-1, by omega⟩)
        obtain ⟨k,hk⟩ := ih z (by dsimp [z]; omega) (by dsimp [z]; omega)
        exact ⟨k+1, shifted_step (shifted_adj (.inr ⟨rfl, by dsimp [z]; omega⟩)) hk⟩
      · have hxy : a = y := Prod.ext (Fin.ext he) (Fin.ext (by omega))
        exact ⟨0, by simp [hxy]⟩
      · let z : DigitPair := (⟨a.1.val-1, by omega⟩, ⟨a.2.val+1, by omega⟩)
        obtain ⟨k,hk⟩ := ih z (by dsimp [z]; omega) (by dsimp [z]; omega)
        exact ⟨k+1, shifted_step (shifted_adj (.inl ⟨by dsimp [z]; omega, rfl⟩)) hk⟩
  exact go _ x h le_rfl

/-- Different occupations have identically zero matrix elements, also at
zero or negative time. -/
theorem timeGate_of_ne {x y : Fin 5 × Fin 5}
    (h : x.1.val + x.2.val ≠ y.1.val + y.2.val) (τ : ℝ) : timeGate τ x y = 0 := by
  rw [timeGate, shifted_exp τ 4, Matrix.smul_apply, smul_eq_mul]
  exact mul_eq_zero.mpr (.inr (exp_entry_zero τ (shifted_pow_zero h)))

/-- At every positive time all entries in a fixed occupation block are
strictly positive, including both extremal diagonal entries. -/
theorem timeGate_pos_iff {τ : ℝ} (hτ : 0 < τ) (x y : Fin 5 × Fin 5) :
    0 < timeGate τ x y ↔ x.1.val + x.2.val = y.1.val + y.2.val := by
  constructor
  · intro hp
    exact by_contra fun hn => hp.ne' (timeGate_of_ne hn τ)
  · intro h
    obtain ⟨k, hk⟩ := shifted_path h
    rw [timeGate, shifted_exp τ 4, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (Real.exp_pos _) (exp_entry_pos shifted_nonneg hτ hk)

theorem timeGate_nonneg {τ : ℝ} (hτ : 0 < τ) (x y : Fin 5 × Fin 5) :
    0 ≤ timeGate τ x y := by
  by_cases h : x.1.val + x.2.val = y.1.val + y.2.val
  · exact ((timeGate_pos_iff hτ x y).mpr h).le
  · exact (timeGate_of_ne h τ).ge

end Haldane.Model
