import SpinOrdering

/-! Finite-depth spatial rotation. The similarity identities do not
presuppose commutation of the two checkerboard layers. -/
namespace SpinTwo.Transfer

/-- (AB)^n A = S (S B S)^n S when A = S². -/
theorem checkerboard {M : Type} [Monoid M] (S B : M) (n : ℕ) :
    (S^2 * B)^n * S^2 = S * (S * B * S)^n * S := by
  induction n with
  | zero => simp [sq]
  | succ n ih =>
    rw [pow_succ' (S^2*B) n, mul_assoc, ih, pow_succ' (S*B*S) n]
    simp only [sq, mul_assoc]

/-- For an invertible S and a charge twist D commuting with it, cyclicity
removes the similarity without requiring B to commute with S. -/
theorem twisted_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    (S Sinv B D : Matrix ι ι ℂ) (n : ℕ)
    (inv : S*Sinv = 1) (inv' : Sinv*S = 1) (twist : S*D = D*S) :
    Matrix.trace ((S^2*B)^n * D) = Matrix.trace ((S*B*S)^n * D) := by
  have pow : (S^2 * B)^n * S = S * (S * B * S)^n := by
    have h := congrArg (fun M => M * Sinv) (checkerboard S B n)
    simpa only [sq, mul_assoc, inv, mul_one] using h
  have eq : (S^2*B)^n * D = S * ((S*B*S)^n * D * Sinv) := by
    rw [← mul_assoc, ← mul_assoc, ← pow, mul_assoc _ S D, twist, mul_assoc, mul_assoc, inv, mul_one]
  rw [eq, Matrix.trace_mul_comm]
  simp only [mul_assoc, inv', mul_one]

/-- At finite depth a neutral competitor cannot exceed the charge-one
mode. Together with a charged multiplet this bounds the spatial purity. -/
theorem spatial_purity (rest : List ℝ) (x t other : ℝ)
    (ht : 0 ≤ t) (head : t ≤ x)
    (neutral : ∀ z ∈ rest, 0 ≤ z ∧ (z ≤ t ∨ z ≤ other))
    (order : other^2 ≤ t*t)
    (normalized : total (x :: t :: t :: t :: rest) = 1) :
    3*squares (x :: t :: t :: t :: rest) ≤ 3*x*x+(1-x)*(1-x) := by
  have h := Order.neutral_second ht rfl order
  apply (purity_bound rest ht head _ normalized).2
  intro z hz
  obtain ⟨hn,lo⟩ := neutral z hz
  exact ⟨hn, lo.elim id (fun hz' => hz'.trans h)⟩

end SpinTwo.Transfer
#print axioms SpinTwo.Transfer.checkerboard
#print axioms SpinTwo.Transfer.twisted_trace
#print axioms SpinTwo.Transfer.spatial_purity
