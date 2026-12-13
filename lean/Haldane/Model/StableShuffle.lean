import Haldane.Model.StableEmbedding
import Haldane.Model.StableMul

/-!
# The four-strand projection is an exact finite shuffle

Insert a new strand by passing it left across the previous ones with
successive exchange probabilities 1/2, then 2/3 and 1/2, then 3/4, 2/3,
and 1/2. The resulting 16 × 16 matrix averages each occupation sector.
All coefficients are checked after clearing a common denominator of 288.
-/
namespace Haldane.Stable
open Matrix

private abbrev Word := Finset (Fin 4)

private def walk (i j : Fin 4) (k : ℕ) (f : Word → ℕ) (s : Word) : ℕ :=
  f s + k * f ((Equiv.swap i j).finsetCongr s)

private def paths (s t : Word) : ℕ :=
  walk 0 1 1 (walk 1 2 2 (walk 0 1 1 (walk 2 3 3 (walk 1 2 2
    (walk 0 1 1 (fun a => if a = t then 1 else 0)))))) s

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem count_paths : ∀ s t : Word,
    paths s t * Nat.choose 4 s.card = if s.card = t.card then 288 else 0 := by
  decide +kernel

private theorem walk_matrix (i j : Fin 4) (k : ℕ) {f : Word → ℕ} {q : ℂ}
    {Q : Matrix Word Word ℂ} {t : Word} (h : ∀ s, (f s : ℂ) = q * Q s t) (s : Word) :
    (walk i j k f s : ℂ) = (q * (1+k)) * (swapStep i j k * Q) s t := by
  have hden : (1:ℂ) + k ≠ 0 := by exact_mod_cast (by omega : 1 + k ≠ 0)
  simp only [walk, Nat.cast_add, Nat.cast_mul, h, Matrix.mul_apply, swapStep, Matrix.of_apply]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib,
    mul_assoc (k:ℂ), ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  field_simp

private noncomputable def shuffle : Matrix Word Word ℂ :=
  swapStep 0 1 1 * (swapStep 1 2 2 * (swapStep 0 1 1 * (swapStep 2 3 3 *
    (swapStep 1 2 2 * swapStep 0 1 1))))

private theorem scaled_shuffle (s t : Word) : (paths s t : ℂ) = 288 * shuffle s t := by
  have h : ∀ a : Word, (↑(if a = t then 1 else 0 : ℕ) : ℂ) =
      (1:ℂ) * (1 : Matrix Word Word ℂ) a t := by
    intro a
    simp [Matrix.one_apply]
  have hw := walk_matrix 0 1 1 (walk_matrix 1 2 2 (walk_matrix 0 1 1
    (walk_matrix 2 3 3 (walk_matrix 1 2 2 (walk_matrix 0 1 1 h))))) s
  rw [Matrix.mul_one] at hw
  norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hw
  unfold paths shuffle
  exact hw

/-- Equality as matrices on *all* four-strand words. -/
theorem project4_decomposition : project4 =
    swapStep 0 1 1 * (swapStep 1 2 2 * (swapStep 0 1 1 * (swapStep 2 3 3 *
      (swapStep 1 2 2 * swapStep 0 1 1)))) := by
  ext s t
  change project4 s t = shuffle s t
  have hc : (Nat.choose 4 s.card : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by simpa using Finset.card_le_univ s : s.card ≤ 4)).ne'
  have h : (paths s t : ℂ) * Nat.choose 4 s.card =
      if s.card = t.card then 288 else 0 := by
    exact_mod_cast count_paths s t
  rw [scaled_shuffle] at h
  simp only [project4, Matrix.of_apply]
  split
  · next he =>
    rw [ite_eq_left he] at h
    field_simp
    linear_combination -h / 288
  · next he =>
    rw [ite_eq_right he] at h
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc)).resolve_left
      (by norm_num)).symm

theorem stable_swapStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (h : i ≠ j) (k : ℕ) : IsStable (swapStep i j k) := by
  rw [← embedPair_swapStep h k]
  exact stable_embedPair h _ (swap_symbol_ne_zero k)

/-- The site projector is stable by six exact two-strand operations. -/
theorem project4_stable : IsStable project4 := by
  rw [project4_decomposition]
  repeat' apply IsStable.mul
  all_goals exact stable_swapStep (by decide) _

end Haldane.Stable
