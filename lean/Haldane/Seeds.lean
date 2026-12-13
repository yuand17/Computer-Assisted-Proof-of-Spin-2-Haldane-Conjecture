import Haldane.Basic

/-! The finite physical inputs and the four starting corners. -/
noncomputable section
namespace Haldane
open Real

structure Inputs (D : Data) : Prop where
  pressure : D.F 296 (23/4) ≤ 4800
  energy296 : D.a 296 ≤ 1/4440
  energy4736 : 0 ≤ D.a 4736

def excess (n v d τ : ℝ) : ℝ := exp (τ * d) * (1 + v * exp (-2 * τ / n)) ^ 2 - 1

def RowTest (n v d τ B V p s : ℝ) : Prop :=
  excess n v d τ * exp (τ / n) ≤ V ∧
  p ≤ 1 / (1 + excess n v d τ * exp ((τ - B) / n)) ^ 2 ∧
  s ≤ 1 / (exp (2 * B * d) * (1 + v * exp (-4 * B / n)) ^ 2)

def Starts (D : Data) : Prop :=
  (264270/1000000 ≤ D.T 592 1598.4 ∧ 360376/1000000 ≤ D.S 296 1598.4) ∨
  (441682/1000000 ≤ D.T 1184 2545.6 ∧ 371942/1000000 ≤ D.S 592 2545.6) ∨
  (494723/1000000 ≤ D.T 2368 4144 ∧ 408172/1000000 ≤ D.S 1184 4144) ∨
  (555164/1000000 ≤ D.T 4736 7340.8 ∧ 437454/1000000 ≤ D.S 2368 7340.8)

end Haldane
