import SpinPrelude

/-! ORDER §3. Local singular-value estimate, global support descent,
and the uniform-field variational test. The embedding of the physical
Hamiltonian into the cut decomposition is kept as a separate interface. -/
namespace SpinTwo.Reflection

/-- Both real and imaginary parts of a Hermitian off-diagonal pair
satisfy the same identity in the singular-vector bases. -/
theorem cut_pair (a b s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (a*(t-s))^2 + (b*(t-s))^2 ≤ (a*t-s*b)^2 + (a*s-t*b)^2 := by
  have h := mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a-b))
  linarith only [h]

/-- The cut in SVD coordinates. The coordinate type may include the
component, cut number, unordered pair, and real/imaginary index.
The diagonal terms (including the field) are squares. -/
theorem cut_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (a b s t : ι → ℝ) (diag : κ → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    (∑ i, ((a i*(t i-s i))^2 + (b i*(t i-s i))^2)) ≤
      (∑ i, ((a i*t i-s i*b i)^2 + (a i*s i-t i*b i)^2)) +
      ∑ j, (diag j)^2 := by
  exact le_add_of_le_of_nonneg
    (Finset.sum_le_sum (fun i _ => cut_pair _ _ _ _ (hs i) (ht i)))
    (Finset.sum_nonneg (fun j _ => sq_nonneg _))

/-- At a minimizing field both reflected trials also attain the minimum.
The support sum then contradicts minimality unless the field vanishes.
Only existence of a global minimizer, not a minimum-support choice, is needed. -/
theorem zero_field_min {X : Type} (E : X → ℝ) (support : X → ℕ) (zero : X)
    (vanish : ∀ x, support x = 0 → x = zero)
    (attains : ∃ x, ∀ y, E x ≤ E y)
    (cut : ∀ x, 0 < support x → ∃ p q,
       E p + E q ≤ 2*E x ∧ support p + support q < 2*support x) :
    ∀ y, E zero ≤ E y := by
  classical
  have ex : ∃ n, ∃ x, support x = n ∧ ∀ y, E x ≤ E y := by
    obtain ⟨x,h⟩ := attains
    exact ⟨_,x,rfl,h⟩
  obtain ⟨x,hx,best⟩ := Nat.find_spec ex
  by_cases h : support x = 0
  · rw [← vanish x h]
    exact best
  obtain ⟨p,q,hpq,size⟩ := cut x (by omega)
  have hp : ∀ y, E p ≤ E y := fun y => by linarith [best p, best q, best y]
  have hq : ∀ y, E q ≤ E y := fun y => by linarith [best p, best q, best y]
  have mp := Nat.find_min' ex (m := support p) ⟨p, rfl, hp⟩
  have mq := Nat.find_min' ex (m := support q) ⟨q, rfl, hq⟩
  omega

/-- Optimize the constant field at b = 2w/N. -/
theorem magnetic {N w E₀ Ew : ℝ} (hN : 0 < N)
    (field : ∀ b : ℝ, E₀ ≤ Ew - 2*b*w + N*b^2/2) :
    E₀ + 2*w^2/N ≤ Ew := by
  have h := field (2*w/N)
  have eq : Ew - 2*(2*w/N)*w + N*(2*w/N)^2/2 = Ew - 2*w^2/N := by
    field_simp
    ring
  rw [eq] at h
  linarith

end SpinTwo.Reflection
#print axioms SpinTwo.Reflection.cut_sum
#print axioms SpinTwo.Reflection.zero_field_min
#print axioms SpinTwo.Reflection.magnetic
