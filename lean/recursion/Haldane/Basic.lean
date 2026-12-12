import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common scalar quantities. Times are in units of inverse exchange. -/
noncomputable section
namespace Haldane

def P (q : ℝ) : ℝ := (1 + q ^ 2 / 3) / (1 + q) ^ 2
def m (q j : ℝ) : ℝ := (1 + 3 * (q / 3) ^ (2 * j)) / (1 + q) ^ (2 * j)
def Phi (q : ℝ) : ℝ := Real.log (3 / q) - 1.001 - q ^ ((3 : ℝ) / 4) / 2

def C (u g j : ℝ) : ℝ := (1 + u * g ^ (2 * j - 1)) / (1 + u * g) ^ j
def A (u g j : ℝ) : ℝ := (1 + u * g ^ (2 * j - 1)) / (1 + u * g ^ (j - 1)) ^ 2

/-- One distinguished largest atom and a countable tail. Finite lists use zero padding. -/
structure Law where
  x : ℝ
  b : ℕ → ℝ
  xpos : 0 < x
  nonneg : ∀ i, 0 ≤ b i
  head : ∀ i, b i ≤ x
  total : HasSum b (1 - x)
  triple : ∀ i, 3 * b i ≤ 1 - x

def Law.moment (d : Law) (s : ℝ) : ℝ := d.x ^ s + ∑' i, d.b i ^ s

/-- Either use the multiplicity inverse or the supplied upper ratio on the tail. -/
def Cap (d : Law) (u g : ℝ) : Prop :=
  0 < u ∧ 0 < g ∧ g ≤ 1 ∧
    ((g = u / 3 ∧ u < 3) ∨ (∀ i, d.b i ≤ g * d.x)) ∧
    1 + u * g ≤ d.moment 2 * (1 + u) ^ 2

def RingSize (n : ℕ) : Prop := 4 ≤ n ∧ Even n

/-- `F` is the shifted partition function, `a` the total deficit, and `gap` the
full spectral gap. The physical hypotheses are kept separate from this data. -/
structure Data where
  F : ℕ → ℝ → ℝ
  a : ℕ → ℝ
  gap : ℕ → ℝ

def Data.T (D : Data) (n : ℕ) (B : ℝ) : ℝ := D.F n (2 * B) / D.F n B ^ 2
def Data.S (D : Data) (w : ℕ) (B : ℝ) : ℝ := D.F (2 * w) (2 * B) / D.F w (2 * B) ^ 2

end Haldane
