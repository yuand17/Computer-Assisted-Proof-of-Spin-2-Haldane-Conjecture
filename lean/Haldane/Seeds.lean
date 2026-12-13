import Haldane.Basic

/-! The finite physical inputs and the three scalar tests of the sharper schedule. -/
noncomputable section
namespace Haldane
open Real

structure Inputs (D : Data) : Prop where
  pressure : D.F 224 8 ≤ 67.3
  energy224 : D.a 224 ≤ 0.00132
  energy312 : D.a 312 ≤ 0.000261
  energy2496 : 0 ≤ D.a 2496

def FirstTest : Prop :=
  (exp (448 * 0.00132) * (1 + (67.3 * exp (-8 * 0.00132) - 1) *
    exp ((8 - 448) / 112))) ^ ((312 : ℝ) / 224) ≤
    exp (448 * 0.000261) * (1 + 96 * exp (-2 * 448 / 312))

def excess (n v d τ : ℝ) : ℝ := exp (τ * d) * (1 + v * exp (-2 * τ / n)) ^ 2 - 1

def RowTest (n v d τ B V p s : ℝ) : Prop :=
  excess n v d τ * exp (τ / n) ≤ V ∧
  p ≤ 1 / (1 + excess n v d τ * exp ((τ - B) / n)) ^ 2 ∧
  s ≤ 1 / (exp (2 * B * d) * (1 + v * exp (-4 * B / n)) ^ 2)

def Starts (D : Data) : Prop :=
  (0.445 ≤ D.T 624 1210 ∧ 0.387 ≤ D.S 312 1210) ∨
  (0.572 ≤ D.T 1248 2184 ∧ 0.399 ≤ D.S 624 2184) ∨
  (0.664 ≤ D.T 2496 4114 ∧ 0.438 ≤ D.S 1248 4114)

end Haldane
