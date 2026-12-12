import Init

/-! Exact integer tests for the moment tables. Each printed decimal
endpoint is an integer multiple of 10^(-24). Energies use units J=1.
No external arithmetic is trusted by the reduction of these tests. -/

namespace SpinTwo.Data

structure Row where
  n : Int
  h : Int
  lo0 : Int
  hi0 : Int
  lo1 : Int
  hi1 : Int
  lo2 : Int
  hi2 : Int
  left : Int
  right : Int

def scale : Int := 10^24
def million : Int := 10^6
def startP : Int := 479500000000000 - 476124821542906
def startQ : Int := 10^14

def cap (k lo hi : Int) : Int := if k < 0 then k*lo else k*hi

/-- Upper numerator for y = -p/q and d = 2/n.
The common positive denominator is scale*n*q². -/
def upper (r : Row) (p q : Int) : Int :=
  cap (p*p*r.n - 2*p*q) r.lo0 r.hi0 +
  cap (2*p*r.n*q - 2*q*q) r.lo1 r.hi1 +
  (r.n*q*q)*r.hi2

def margin (r : Row) (p q : Int) : Int :=
  (-(upper r p q) * 10^12) / (scale*r.n*q*q)

/-- Every row label and both printed margins are checked, even on
the run that stopped. The source logs and table are joined by row number. -/
def matchesLog (p q : Int) : List Row → Bool
  | [] => true
  | r :: rs => decide (r.left = margin r (p*r.n) q ∧ r.right = margin r r.h million)
    && matchesLog r.h (million*r.n) rs

def tests (k p q : Int) (r : Row) : Bool :=
  decide (k < r.n ∧ r.n % 2 = 0 ∧ upper r (p*r.n) q < 0 ∧ upper r r.h million < 0)

/-- Only a sequence of strict signs reaching the intended 164-site
energy can certify the handoff. Comparisons with logs are separate. -/
def passes (k p q : Int) : List Row → Bool
  | [] => decide (k = 164 ∧ p = 6068 ∧ q = 164000000)
  | r :: rs => tests k p q r && passes r.n r.h (million*r.n) rs

/-- Diagnose the original stop without declaring it an energy bound. -/
def stoppedAt146 (k p q : Int) : List Row → Bool
  | [] => false
  | r :: rs => if tests k p q r then stoppedAt146 r.n r.h (million*r.n) rs else
      decide (r.n = 146 ∧ r.left = 17705109 ∧ r.right = -387931 ∧
        upper r (p*r.n) q < 0 ∧ 0 < upper r r.h million ∧ rs.length = 0)

end SpinTwo.Data
