import Haldane.Model.MinorBinet
import Haldane.Model.MinorExchange
import Haldane.Model.MinorHessian

/-!
# Sector comparison by a fixed pair of adjacent rows

The orthonormal eigenvectors have already been mapped to the strand
coordinates in the columns of `u`. Their norms need not be one. The
constants controlling both neighbouring diagonal entries may depend on
the pair of rows, but must be independent of the power. Instead of
extracting roots explicitly we use the unbounded growth of a ratio > 1.
-/
noncomputable section
namespace Haldane.Model.Minor

variable {ι α : Type} [DecidableEq ι] [Fintype α]

def gram (lam x y : α → ℝ) (r : ℕ) : ℝ :=
  ∑ i, lam i ^ r * x i * y i

theorem gram_diag (lam x : α → ℝ) (r : ℕ) :
    gram lam x x r = ∑ i, lam i ^ r * x i ^ 2 := by
  simp only [gram, sq, mul_assoc]

theorem gram_diag_nonneg {lam : α → ℝ} (hp : ∀ i, 0 ≤ lam i)
    (x : α → ℝ) (r : ℕ) : 0 ≤ gram lam x x r := by
  rw [gram_diag]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (hp i) r) (sq_nonneg _)

theorem gram_diag_le {lam : α → ℝ} {b : ℝ} (hp : ∀ i, 0 ≤ lam i)
    (ht : ∀ i, lam i ≤ b) (x : α → ℝ) (r : ℕ) :
    gram lam x x r ≤ b ^ r * ∑ i, x i ^ 2 := by
  rw [gram_diag]
  exact diag_upper _ _ (fun i => pow_le_pow_left₀ (hp i) (ht i) r)

/-- Comparing powers cancels any fixed prefactor, even when only
strictly positive integer powers have a stability bound. -/
private theorem base_le {x y a b : ℝ} (hy : 0 < y) (ha : 0 < a)
    (h : ∀ r : ℕ, 0 < r → a * x ^ r ≤ b * y ^ r) : x ≤ y := by
  by_contra! hxy
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (max 1 (b/a)) ((one_lt_div hy).mpr hxy)
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun e => by
    rw [e, pow_zero] at hr
    exact (not_lt_of_ge (le_max_left _ _)) hr
  have hm := (le_max_right _ _).trans_lt hr
  rw [div_pow, div_lt_div_iff₀ ha (pow_pos hy r), mul_comm _ a] at hm
  exact (h r hr0).not_gt hm

private theorem pair_bound (lam x y : α → ℝ) (hp : ∀ i, 0 < lam i) (i j : α)
    (hij : i ≠ j) (ht : ∀ k, lam k ≤ lam i)
    (hne : x i * y j - x j * y i ≠ 0)
    {b C : ℝ} (hb : 0 < b)
    (test : ∀ r : ℕ, 0 < r → ∃ a : ℝ, 0 ≤ a ∧ a ≤ b ^ r * C ∧
      (a - gram lam x x r * gram lam y y r - gram lam x y r ^ 2) ^ 2 -
        4 * (gram lam x x r * gram lam y y r) * gram lam x y r ^ 2 ≤ 0) :
    lam j ^ 2 ≤ b := by
  let z := x i * y j - x j * y i
  let X := ∑ k, x k ^ 2
  let Y := ∑ k, y k ^ 2
  have hz : 0 < z^2 := sq_pos_of_ne_zero hne
  refine base_le (a := (z^2)^2) (b := 4*C*X*Y) hb (by positivity) ?_
  intro r hr
  obtain ⟨a, ha, hC, htest⟩ := test r hr
  have hnn (k : α) : 0 ≤ lam k := (hp k).le
  have hlow : lam i ^ r * lam j ^ r * z^2 ≤
      gram lam x x r * gram lam y y r - gram lam x y r ^ 2 := by
    rw [gram_diag, gram_diag]
    exact minor_lower (fun k => lam k ^ r) x y (fun k => pow_nonneg (hnn k) r) i j hij
  have hnn' := mul_nonneg (mul_nonneg (pow_nonneg (hnn i) r)
    (pow_nonneg (hnn j) r)) hz.le
  have hX := gram_diag_nonneg hnn x r
  have hY := gram_diag_nonneg hnn y r
  have hupper := minor_upper_sq ha (mul_nonneg hX hY) (sub_nonneg.mp (hnn'.trans hlow)) htest
  have hdiag := mul_le_mul (gram_diag_le hnn ht x r) (gram_diag_le hnn ht y r)
    hY (hX.trans (gram_diag_le hnn ht x r))
  apply (mul_le_mul_iff_right₀ (pow_pos (pow_pos (hp i) r) 2)).mp
  calc
    (lam i ^ r) ^ 2 * ((z^2)^2 * (lam j ^ 2)^r) =
        (lam i ^ r * lam j ^ r * z^2)^2 := by
      rw [← pow_mul (lam j) 2 r, Nat.mul_comm 2 r, pow_mul (lam j) r 2]
      ring
    _ ≤ _ := pow_le_pow_left₀ hnn' hlow 2
    _ ≤ _ := hupper
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 4))
      hdiag (mul_nonneg hX hY) (mul_nonneg (by norm_num) (ha.trans hC))
    _ = (lam i ^ r) ^ 2 * (4*C*X*Y * b^r) := by unfold X Y; ring

/-- The sector eigenvalue comparison. It works for any non-leading
column j. The top column need only be nowhere zero on its sector. -/
theorem ordering {k : ℕ} (lam : α → ℝ) (u : Finset ι → α → ℝ)
    (hp : ∀ i, 0 < lam i) (i j : α) (hij : i ≠ j) (ht : ∀ d, lam d ≤ lam i)
    (hx : ∀ s, s.card = k → u s i ≠ 0)
    (hxy : ¬ ∃ c : ℝ, ∀ s, s.card = k → u s j = c * u s i)
    {b : ℝ} (hb : 0 < b)
    (test : ∀ s t : Finset ι, s.card = k → t.card = k → (s \ t).card = 1 →
      (t \ s).card = 1 → ∃ C : ℝ, ∀ r : ℕ, 0 < r → ∃ a : ℝ,
      0 ≤ a ∧ a ≤ b ^ r * C ∧
      (a - gram lam (u s) (u s) r * gram lam (u t) (u t) r - gram lam (u s) (u t) r ^ 2) ^ 2 -
        4 * (gram lam (u s) (u s) r * gram lam (u t) (u t) r) *
          gram lam (u s) (u t) r ^ 2 ≤ 0) :
    lam j ^ 2 ≤ b := by
  obtain ⟨s, t, hs, ht', hst, hts, hn⟩ := exists_exchange (fun s => u s i) (fun s => u s j) hx hxy
  obtain ⟨_, h⟩ := test s t hs ht' hst hts
  exact pair_bound lam (u s) (u t) hp i j hij ht hn hb h

theorem sector_energy {E l r : ℝ}
    (h : Real.exp (-E)^2 ≤ Real.exp (-l) * Real.exp (-r)) :
    (l+r)/2 ≤ E := by
  rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h
  linarith

end Haldane.Model.Minor
