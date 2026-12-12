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
  cutoff : ℕ
  cx : Cross
  cy : Cross
  dt : Direct
  ds : Direct

def coverOK (w W x beta r : ℕ) : Bool :=
  decide (W < 6200) ||
  (decide (0 < r ∧ r < M ∧ M * (M^2 + 3*r^2) < x * (M + 3*r)^2) &&
    lower w 1 beta r)

def linkOK (cap beta : ℕ) (a b : Point) (c : Link) : Bool :=
  decide (a.w < b.w ∧ b.w ≤ 2*a.w ∧ b.w % 2 = 0 ∧ a.p ≤ M) &&
  upper a.w b.w cap c.nextCap &&
  crossOK a.w b.w a.p a.s M c.x c.cx &&
  crossOK a.w b.w a.s a.p cap c.y c.cy &&
  directOK a.w b.w c.x c.nextCap b.p c.dt &&
  directOK a.w b.w c.y M b.s c.ds &&
  coverOK a.w b.w c.x beta c.cutoff

def entryOK (a b : Point) (c : Cross) (d : Direct) : Bool :=
  decide (a.w < b.w ∧ b.w ≤ 2*a.w ∧ b.w % 2 = 0 ∧ b.w < 6200) &&
    crossOK a.w b.w a.p a.s M b.p c && directOK a.w b.w a.s M b.s d

def AtPoint (D : Data) (z : ℝ) (a : Point) : Prop :=
  RingSize a.w ∧ val a.p ≤ D.T (2*a.w) (z*a.w) ∧ val a.s ≤ D.S a.w (z*a.w)

def Prefix (D : Data) (w : ℕ) : Prop :=
  ∀ L : ℕ, RingSize L → L < 2*w → 1/6200 < D.gap L

def Reached (D : Data) (z : ℝ) (a : Point) : Prop := AtPoint D z a ∧ Prefix D a.w

structure Settings (z : ℝ) (cap beta : ℕ) : Prop where
  positive : 0 < z
  thermal : exp (-z) ≤ val cap
  cutoff : val beta ≤ exp (-z/6200)

end Haldane.Cert
