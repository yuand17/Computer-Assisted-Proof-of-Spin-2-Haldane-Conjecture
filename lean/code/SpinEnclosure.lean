import SpinRows
import SpinPrelude

/-! Soundness of the integer endpoint tests as bounds on the real polynomial.
The box is a hypothesis about unnormalized raw moments, not a claim that
a matrix calculation producing the box has already been verified. -/

namespace SpinTwo.Data

def Inside (lo hi : ℤ) (x : ℝ) : Prop :=
  (lo : ℝ) ≤ scale*x ∧ (scale : ℝ)*x ≤ hi

def Box (r : Row) (a b c : ℝ) : Prop :=
  Inside r.lo0 r.hi0 a ∧ Inside r.lo1 r.hi1 b ∧ Inside r.lo2 r.hi2 c

theorem cap_sound {x : ℝ} {l h : ℤ} (k : ℤ) (hx : Inside l h x) :
    (k : ℝ)*(scale*x) ≤ (cap k l h : ℝ) := by
  unfold cap
  split
  next hk =>
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonpos_left hx.1 (by exact_mod_cast hk.le)
  next hk =>
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast le_of_not_gt hk)

/-- Clear positive denominators, then maximize the two signed terms
separately. No assumption on the signs of the first or second moments. -/
theorem upper_sound {r : Row} {a b c : ℝ} {p q : ℤ}
    (hn : 0 < r.n) (hq : 0 < q) (box : Box r a b c)
    (negative : upper r p q < 0) :
    B a b c (2/r.n) (-(p : ℝ)/q) < 0 := by
  have npos : 0 < (r.n : ℝ) := by exact_mod_cast hn
  have qpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have spos : 0 < (scale : ℝ) := by norm_num [scale]
  have zeroth := cap_sound (p*p*r.n-2*p*q) box.1
  have first := cap_sound (2*p*r.n*q-2*q*q) box.2.1
  have second := mul_le_mul_of_nonneg_left box.2.2.2
    (show 0 ≤ (r.n : ℝ)*q*q by positivity)
  have neg : (upper r p q : ℝ) < 0 := by exact_mod_cast negative
  unfold upper at neg
  push_cast at zeroth first neg
  have identity : (scale : ℝ)*r.n*q*q * B a b c (2/r.n) (-(p : ℝ)/q) =
      ((p : ℝ)*p*r.n-2*p*q)*(scale*a) +
      (2*(p : ℝ)*r.n*q-2*q*q)*(scale*b) + (r.n : ℝ)*q*q*(scale*c) := by
    unfold B
    field_simp
    ring
  have h : (scale : ℝ)*r.n*q*q * B a b c (2/r.n) (-(p : ℝ)/q) < 0 := by
    rw [identity]
    exact lt_of_le_of_lt (add_le_add (add_le_add zeroth first) second) neg
  exact neg_of_mul_neg_right h (by positivity)

def ValidRow (x : ℤ → ℝ) (r : Row) : Prop :=
  ∃ z : List (ℝ × ℝ), Box r (mass z) (firstMoment z) (secondMoment z) ∧
    ∀ p ∈ z, 0 ≤ p.2 ∧ (p.1 = x r.n ∨ x r.n + 2/r.n ≤ p.1)

/-- Interpret one pair of signs, using only a gap on the spectral
support, the incoming density bound, and the moment box. -/
theorem step {x : ℤ → ℝ} {r : Row} {p q : ℤ}
    (hn : 0 < r.n) (hq : 0 < q) (valid : ValidRow x r)
    (incoming : -(p : ℝ)/q ≤ x r.n / r.n)
    (left : upper r (p*r.n) q < 0) (right : upper r r.h million < 0) :
    -(r.h : ℝ)/((million*r.n : ℤ) : ℝ) < x r.n / r.n := by
  obtain ⟨z,box,spec⟩ := valid
  have npos : 0 < (r.n : ℝ) := by exact_mod_cast hn
  have l := upper_sound hn hq box left
  have u := upper_sound hn (by norm_num [million] : 0 < million) box right
  have floor : -((p*r.n : ℤ) : ℝ)/q ≤ x r.n := by
    rw [Int.cast_mul, ← neg_mul, ← div_mul_eq_mul_div]
    exact (le_div_iff₀ npos).mp incoming
  have strict := two_endpoints z (by positivity : 0 < (2:ℝ)/r.n) spec floor l u
  rw [Int.cast_mul, div_mul_eq_div_div]
  exact div_lt_div_of_pos_right strict npos

end SpinTwo.Data
#print axioms SpinTwo.Data.step
