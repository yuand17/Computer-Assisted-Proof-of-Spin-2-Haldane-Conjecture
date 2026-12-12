import SpinRayleigh

/-! Two rows of a finite spectral decomposition. Positivity of every
Cauchy--Binet summand lets us retain the two leading columns even when the
embedding into the strand space is not isometric. -/
namespace SpinTwo.Order

open Finset
variable {ι : Type} [Fintype ι]

noncomputable def pairing (p u v : ι → ℝ) : ℝ := ∑ i, p i * u i * v i
noncomputable def wedge (u v : ι → ℝ) (i j : ι) := u i * v j - v i * u j

theorem gram_identity (p u v : ι → ℝ) :
    (∑ i, ∑ j, p i * p j * (wedge u v i j)^2) =
      2*(pairing p u u * pairing p v v - (pairing p u v)^2) := by
  have row (i : ι) :
      (∑ j, p i * p j * (wedge u v i j)^2) =
      (p i*u i*u i)*pairing p v v + (p i*v i*v i)*pairing p u u -
        (p i*u i*v i)*(2*pairing p u v) := by
    simp only [pairing, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold wedge
    ring
  simp_rw [row]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
  unfold pairing
  ring

theorem gram_lower {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (u v : ι → ℝ) (a b : ι) :
    p a * p b * wedge u v a b ^ 2 ≤
      pairing p u u * pairing p v v - pairing p u v ^ 2 := by
  classical
  let f (i j : ι) := p i * p j * (wedge u v i j)^2
  have nn (i j : ι) : 0 ≤ f i j :=
    mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)
  have nonnegRow (i : ι) : 0 ≤ ∑ j, f i j := sum_nonneg fun j _ => nn i j
  have total : (∑ i, ∑ j, f i j) =
      2*(pairing p u u * pairing p v v - pairing p u v ^ 2) := gram_identity p u v
  by_cases eq : a = b
  · subst b
    have n : 0 ≤ ∑ i, ∑ j, f i j := sum_nonneg fun i _ => nonnegRow i
    have z : wedge u v a a = 0 := by unfold wedge; ring
    rw [z, zero_pow (by decide : 2 ≠ 0), mul_zero]
    linarith only [n,total]
  have rows : (∑ i ∈ ({a,b} : Finset ι), ∑ j, f i j) ≤ ∑ i, ∑ j, f i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonnegRow i)
  rw [sum_pair eq] at rows
  have ab : f a b ≤ ∑ j, f a j := single_le_sum (fun j _ => nn a j) (mem_univ b)
  have ba : f b a ≤ ∑ j, f b j := single_le_sum (fun j _ => nn b j) (mem_univ a)
  have swap : f b a = f a b := by unfold f wedge; ring
  change f a b ≤ _
  linarith only [total, rows, ab, ba, swap]

/-- Geometric comparison, with no implicit exchange of limits. -/
theorem geometric_order {x y c C : ℝ} (hy : 0 < y) (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → c*x^n ≤ C*y^n) : x ≤ y := by
  by_contra! hxy
  have r : 1 < x/y := (one_lt_div hy).mpr hxy
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/c) r
  have big : C/c < (x/y)^(n+1) := hn.trans (pow_right_strictMono₀ r (Nat.lt_succ_self n))
  rw [div_pow, div_lt_div_iff₀ hc (pow_pos hy _)] at big
  linarith only [big, h (n+1) (by omega)]

/-- From positive adjacent top overlaps to an exchanging pair with a
nonzero wedge. Connectedness is expressed by constancy of every function
which agrees on the edges. -/
theorem adjacent_wedge {V : Type} (adj : V → V → Prop)
    (connected : ∀ f : V → ℝ, (∀ i j, adj i j → f i = f j) → ∀ i j, f i = f j)
    (u v : V → ℝ) (hu : ∀ i, 0 < u i)
    (independent : ∃ i j, u i*v j ≠ v i*u j) :
    ∃ i j, adj i j ∧ u i*v j ≠ v i*u j := by
  by_contra! h
  have localEq (i j : V) (e : adj i j) : v i / u i = v j / u j := by
    rw [div_eq_div_iff (hu i).ne' (hu j).ne']
    linarith only [h i j e]
  obtain ⟨i,j,ne⟩ := independent
  have g := connected (fun k => v k / u k) localEq i j
  rw [div_eq_div_iff (hu i).ne' (hu j).ne'] at g
  exact ne (by linarith)

end SpinTwo.Order
#print axioms SpinTwo.Order.gram_lower
#print axioms SpinTwo.Order.geometric_order
#print axioms SpinTwo.Order.adjacent_wedge
