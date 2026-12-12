import SpinGram

/-! ORDER (3). The weights are eigenvalues before taking powers. Rows u
and v may be rows of a nonisometric embedding times an orthogonal matrix.
Only the two exterior occupation diagonals need a supplied growth bound. -/
namespace SpinTwo.Order

open Finset
variable {ι : Type} [Fintype ι]

theorem diag_bound (p u : ι → ℝ) {a : ι} (hp : ∀ i, 0 ≤ p i)
    (top : ∀ i, p i ≤ p a) (n : ℕ) :
    0 ≤ pairing (fun i => p i ^ n) u u ∧
    pairing (fun i => p i ^ n) u u ≤ (∑ i, u i ^ 2) * p a ^ n := by
  unfold pairing
  constructor
  · apply sum_nonneg
    intro i _
    rw [mul_assoc]
    exact mul_nonneg (pow_nonneg (hp i) n) (mul_self_nonneg _)
  · rw [sum_mul]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hp i) (top i) n) (sq_nonneg (u i))
    linarith only [h]

theorem spectral_order (p u v : ι → ℝ) (a b : ι)
    (hp : ∀ i, 0 < p i) (top : ∀ i, p i ≤ p a)
    (hu : u a ≠ 0) (indep : wedge u v a b ≠ 0)
    {l r K : ℝ} (hl : 0 < l) (hr : 0 < r)
    (U I : ℕ → ℝ)
    (outside : ∀ n : ℕ, 0 < n → 0 ≤ U n * I n ∧ U n * I n ≤ K * (l*r)^n)
    (exchange : ∀ n : ℕ, 0 < n →
      let w := fun i => p i ^ n
      0 ≤ pairing w u v ∧ ExchangeStable (U n) (I n)
        (pairing w u u) (pairing w v v) (pairing w u v)) :
    (p b)^2 ≤ l*r := by
  let A := ∑ i, u i ^ 2
  let B := ∑ i, v i ^ 2
  apply geometric_order (c := (wedge u v a b)^4) (C := 4*K*A*B)
    (mul_pos hl hr) (by positivity)
  intro n hn
  let w := fun i => p i ^ n
  let s := pairing w u u
  let t := pairing w v v
  let c := pairing w u v
  have hw (i : ι) : 0 < w i := pow_pos (hp i) n
  have sp : 0 < s := by
    have ha := mul_pos (hw a) (mul_self_pos.mpr hu)
    unfold s pairing
    refine lt_of_lt_of_le (b := w a * u a * u a) (by rwa [mul_assoc]) ?_
    exact single_le_sum (f := fun i => w i * u i * u i) (fun i _ => by
      rw [mul_assoc]
      exact mul_nonneg (hw i).le (mul_self_nonneg _)) (mem_univ a)
  have hs : s ≤ A*p a^n := (diag_bound p u (fun i => (hp i).le) top n).2
  have ht : 0 ≤ t ∧ t ≤ B*p a^n := diag_bound p v (fun i => (hp i).le) top n
  have lo : p a^n*p b^n*wedge u v a b ^ 2 ≤ s*t-c^2 :=
    gram_lower (fun i => (hw i).le) u v a b
  have lo0 : 0 ≤ p a^n*p b^n*wedge u v a b ^ 2 :=
    mul_nonneg (mul_pos (hw a) (hw b)).le (sq_nonneg _)
  have up : (s*t-c^2)^2 ≤ 4*(U n*I n)*(s*t) :=
    minor_upper sp (exchange n hn).1 (outside n hn).1 (lo0.trans lo) (exchange n hn).2
  have st : s*t ≤ (A*p a^n)*(B*p a^n) :=
    mul_le_mul hs ht.2 ht.1 (sp.le.trans hs)
  apply le_of_mul_le_mul_right _ (show 0 < (p a^n)^2 from pow_pos (hw a) 2)
  calc
    _ = (p a^n*p b^n*wedge u v a b ^ 2)^2 := by
      rw [← pow_mul (p b), Nat.mul_comm 2 n, pow_mul]
      ring
    _ ≤ (s*t-c^2)^2 := pow_le_pow_left₀ lo0 lo 2
    _ ≤ 4*(U n*I n)*(s*t) := up
    _ ≤ 4*(K*(l*r)^n)*((A*p a^n)*(B*p a^n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (outside n hn).2 (by norm_num)) st
        (mul_nonneg sp.le ht.1)
        (mul_nonneg (by norm_num) ((outside n hn).1.trans (outside n hn).2))
    _ = _ := by ring

/-- Time direction. Apply this to p b = exp(-E₂). -/
theorem heat_energy {E₂ Em Ep : ℝ}
    (h : Real.exp (-E₂)^2 ≤ Real.exp (-Em)*Real.exp (-Ep)) :
    Em + Ep ≤ 2*E₂ := by
  rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h
  linarith

/-- Space direction at zero charge, using reversal of the two neighbors. -/
theorem neutral_second {second plus minus : ℝ}
    (hplus : 0 ≤ plus) (rev : minus = plus) (h : second^2 ≤ minus*plus) :
    second ≤ plus := by
  rw [rev, ← sq] at h
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hplus h

end SpinTwo.Order
#print axioms SpinTwo.Order.spectral_order
#print axioms SpinTwo.Order.heat_energy
#print axioms SpinTwo.Order.neutral_second
