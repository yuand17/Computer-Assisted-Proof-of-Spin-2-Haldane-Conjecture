import SpinGram

/-! Spatial powers at finite depth, followed by the temperature-independent
order of the shifted ground energy per site. No thermodynamic limit is used. -/
namespace SpinTwo.Transfer

open Finset Filter Topology

/-- A power norm inequality proved without real powers or dimension factors. -/
theorem powers {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) {n m : ℕ} (hnm : n ≤ m) :
    (∑ i, p i^m)^n ≤ (∑ i, p i^n)^m := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ p univ_nonempty
  have hmax : p a ^ n ≤ ∑ i, p i ^ n :=
    single_le_sum (fun i _ => pow_nonneg (hp i) n) (mem_univ a)
  have nn (k : ℕ) : 0 ≤ ∑ i, p i^k := sum_nonneg (fun i _ => pow_nonneg (hp i) k)
  have split : (∑ i, p i^m) ≤ (p a)^(m-n) * ∑ i, p i^n := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    calc
      _ = p i^(m-n) * p i^n := by rw [← pow_add, Nat.sub_add_cancel hnm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hp i) (ha i hi) _) (pow_nonneg (hp i) n)
  calc
    _ ≤ ((p a)^(m-n) * ∑ i, p i^n)^n := pow_le_pow_left₀ (nn m) split n
    _ = ((p a)^n)^(m-n) * (∑ i, p i^n)^n := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (∑ i, p i^n)^(m-n) * (∑ i, p i^n)^n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (hp a) n) hmax _)
        (pow_nonneg (nn n) n)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hnm]

/-- At each depth, the same finite list supplies both moments.
The dimension may grow without bound and no spectral limit is assumed. -/
theorem limit_powers {ι : ℕ → Type} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (p : (k : ℕ) → ι k → ℝ) (hp : ∀ k i, 0 ≤ p k i)
    {n m : ℕ} (hnm : n ≤ m) {Zₙ Zₘ : ℝ}
    (sn : Tendsto (fun k => ∑ i, p k i^n) atTop (𝓝 Zₙ))
    (sm : Tendsto (fun k => ∑ i, p k i^m) atTop (𝓝 Zₘ)) :
    Zₘ^n ≤ Zₙ^m :=
  le_of_tendsto_of_tendsto (sm.pow n) (sn.pow m)
    (Eventually.of_forall fun k => powers (p k) (hp k) hnm)

/-- The finite thermal trace is sandwiched by the leading Boltzmann weight
and the same weight multiplied by the number of states. -/
theorem thermal_bounds {ι : Type} [Fintype ι] (E : ι → ℝ)
    (a : ι) (low : ∀ i, E a ≤ E i) (k : ℕ) :
    Real.exp (-E a)^k ≤ ∑ i, Real.exp (-E i)^k ∧
    (∑ i, Real.exp (-E i)^k) ≤ (Fintype.card ι : ℝ)*Real.exp (-E a)^k := by
  constructor
  · exact single_le_sum (fun i _ => (pow_pos (Real.exp_pos _) k).le) (mem_univ a)
  · calc
      _ ≤ ∑ _i : ι, Real.exp (-E a)^k := sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg (low i))) k)
      _ = _ := by simp

/-- If spatial powers compare lengths 2n and 2m at each positive integer
temperature parameter k, then x₂ₙ/(2n) ≤ x₂ₘ/(2m). The proof uses only
finite spectra at the two lengths and an Archimedean comparison. -/
theorem density {ι κ : Type} [Fintype ι] [Fintype κ]
    (E : ι → ℝ) (F : κ → ℝ) (a : ι) (b : κ)
    (ea : ∀ i, E a ≤ E i) (fb : ∀ j, F b ≤ F j)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (spatial : ∀ k : ℕ, 0 < k →
      (∑ j, Real.exp (-F j)^k)^n ≤ (∑ i, Real.exp (-E i)^k)^m) :
    E a / (2*n : ℝ) ≤ F b / (2*m : ℝ) := by
  have comp : Real.exp (-F b)^n ≤ Real.exp (-E a)^m := by
    apply Order.geometric_order (c := 1) (C := (Fintype.card ι : ℝ)^m)
      (by positivity) (by norm_num)
    intro k hk
    have low := (thermal_bounds F b fb k).1
    have high := (thermal_bounds E a ea k).2
    have mid := spatial k hk
    have h := (pow_le_pow_left₀ (by positivity) low n).trans
      (mid.trans (pow_le_pow_left₀ (by positivity) high m))
    rw [mul_pow] at h
    rw [one_mul, ← pow_mul, Nat.mul_comm n k, pow_mul, ← pow_mul (Real.exp (-E a)),
      Nat.mul_comm m k, pow_mul]
    exact h
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp] at comp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [comp]

end SpinTwo.Transfer
#print axioms SpinTwo.Transfer.limit_powers
#print axioms SpinTwo.Transfer.density
