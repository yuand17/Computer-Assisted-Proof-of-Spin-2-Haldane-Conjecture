import Haldane.Corner

/-! Pure integer side conditions for rational witnesses. All powers in the
tests are natural powers. The witnesses do not supply any physical data. -/
namespace Haldane.Cert

def M : ℕ := 10000000000
noncomputable def val (a : ℕ) : ℝ := (a : ℝ) / (M : ℝ)
noncomputable def ratio (w W : ℕ) : ℝ := (W : ℝ) / (w : ℝ)

-- Reduce the exponent before taking powers. Most widths share large
-- factors, so the kernel only needs small integers in each exponent.
def lower (a b x y : ℕ) : Bool :=
  let k := a.gcd b
  decide (y^(b/k) * M^(a/k) ≤ x^(a/k) * M^(b/k))

def upper (a b x y : ℕ) : Bool :=
  let k := a.gcd b
  decide (x^(a/k) * M^(b/k) ≤ y^(b/k) * M^(a/k))

def invOK (p cap u g : ℕ) : Bool :=
  decide (0 < u ∧ 0 < g ∧ g ≤ M ∧ ((u = 3*g ∧ u < 3*M) ∨ cap ≤ g) ∧
    M * (M^2 + u*g) ≤ p * (M + u)^2)

/-- Lower bound `a` for g^(2j-1), upper bound `b` for (1+ug)^j, with an
intermediate rational upper bound `d` on 1+ug. The base p^j is bounded below by k. -/
structure Cross where
  u : ℕ
  g : ℕ
  a : ℕ
  d : ℕ
  b : ℕ
  k : ℕ

def crossOK (w W p s cap X : ℕ) (c : Cross) : Bool :=
  invOK s cap c.u c.g &&
  lower (2*W-w) w c.g c.a && lower W w p c.k &&
  decide (M^2 + c.u*c.g ≤ c.d*M ∧ 0 < c.b ∧ X*c.b*M ≤ c.k*(M^2 + c.u*c.a)) &&
  upper W w c.d c.b

/-- Bounds a ≤ g^(2j-1) and g^(j-1) ≤ b. -/
structure Direct where
  u : ℕ
  g : ℕ
  a : ℕ
  b : ℕ

def directOK (w W p cap X : ℕ) (c : Direct) : Bool :=
  invOK p cap c.u c.g &&
  lower (2*W-w) w c.g c.a && upper (W-w) w c.g c.b &&
  decide (X * (M^2 + c.u*c.b)^2 ≤ M^3 * (M^2 + c.u*c.a))

end Haldane.Cert
