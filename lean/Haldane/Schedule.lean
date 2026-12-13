import Haldane.IntegerTests

/-! The finite schedule is a chain of assertions about pairs of purities.
Each link carries its own rounded witnesses. No iteration count or particular
rule for rounding the next even width is needed for soundness. -/
namespace Haldane.Cert
open Real

structure Point where
  w : ℕ
  p : ℕ
  s : ℕ

structure Link where
  x : ℕ
  y : ℕ
  nextCap : ℕ
  cx : Cross
  cy : Cross
  dt : Direct
  ds : Direct

def linkOK (cap : ℕ) (a b : Point) (c : Link) : Bool :=
  decide (a.w < b.w ∧ b.w ≤ 2*a.w ∧ b.w % 2 = 0) &&
  upper a.w b.w cap c.nextCap &&
  crossOK a.w b.w a.p a.s M c.x c.cx &&
  crossOK a.w b.w a.s a.p cap c.y c.cy &&
  directOK a.w b.w c.x c.nextCap b.p c.dt &&
  directOK a.w b.w c.y M b.s c.ds

def entryOK (a b : Point) (c : Cross) (d : Direct) : Bool :=
  decide (a.w < b.w ∧ b.w ≤ 2*a.w ∧ b.w % 2 = 0) &&
    crossOK a.w b.w a.p a.s M b.p c && directOK a.w b.w a.s M b.s d

def AtPoint (D : Data) (z : ℝ) (a : Point) : Prop :=
  RingSize a.w ∧ val a.p ≤ D.T (2*a.w) (z*a.w) ∧ val a.s ≤ D.S a.w (z*a.w)

structure Settings (z : ℝ) (cap : ℕ) : Prop where
  positive : 0 < z
  thermal : exp (-z) ≤ val cap

end Haldane.Cert
