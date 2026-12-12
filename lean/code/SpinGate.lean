import Init

/-!
# Local spin-two checks for the two transfer directions

Occupations are doubled-spin indices shifted by two. The basis states at one
site are normalized symmetric sums over four binary strands. The finite tests
below run by kernel reduction. No exponentials or product limits are assumed.
-/
namespace SpinTwo.Gate

def mult : Nat → Nat
  | 0 | 4 => 1
  | 1 | 3 => 4
  | 2 => 6
  | _ => 0

/-- Count four-bit words in each occupation class. -/
theorem multiplicity : ∀ a : Fin 5,
    ((List.range 16).filter (fun n =>
      n % 2 + n/2 % 2 + n/4 % 2 + n/8 % 2 == a.val)).length = mult a.val := by
  decide +kernel

/-- The normalized raising amplitude squared, with denominators cleared.
The numerator counts all possible one-strand raises from the uniform word sum. -/
theorem raising : ∀ a : Fin 4,
    (mult a.val * (4-a.val)) ^ 2 =
      (4-a.val) * (a.val+1) * (mult a.val * mult (a.val+1)) := by
  decide +kernel

/-- Complementing a four-bit occupation preserves the normalization. -/
theorem flip : ∀ a : Fin 5, mult (4-a.val) = mult a.val := by
  decide +kernel

/-- The reshaped bond conserves its new charge precisely for the old
charge-conserving entries. Its seam exponent is the transferred occupation. -/
theorem turn (a b a' b' : Fin 5) :
    (a'.val + (4-a.val) = (4-b'.val) + b.val ↔ a'.val + b'.val = a.val + b.val) ∧
    (a'.val : Int) + ((4-a.val : Nat) : Int) - 4 = (a'.val : Int) - a.val ∧
    mult a'.val * mult (4-a.val) * mult (4-b'.val) * mult b.val =
      mult a'.val * mult a.val * mult b'.val * mult b.val := by
  rw [flip a, flip b']
  constructor
  · omega
  · exact ⟨by omega, rfl⟩

/-- A seam cuts disjoint pairs of time sites. The sum is the total charge. -/
theorem seam (pairs : List (Fin 5 × Fin 5)) :
    (pairs.map (fun p => (p.1.val : Int) - p.2.val)).sum =
    (pairs.map (fun p => ((p.1.val : Int) - 2) + (((4-p.2.val : Nat) : Int) - 2))).sum := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

open Lean.Grind
variable {R : Type} [CommRing R]

/-- Four times the signed strand gate symbol, in Hadamard coordinates.
Exactly one positive square remains when the gate parameter is nonnegative. -/
theorem heat_form (x y u v c : R) :
    4*((x+u)*(y+v)+c*(x+y)*(u+v)) =
    (1+c)*(x+y+u+v)^2 - (x-y+u-v)^2 - c*(x+y-u-v)^2 := by
  grind

/-- Eight times the averaged swap symbol, with all denominators cleared. -/
theorem swap_form (x y u v : R) :
    4*((x+u)*(y+v)+(x+v)*(y+u)) =
    2*(x+y+u+v)^2 - (x-y+u-v)^2 - (x-y-u+v)^2 := by
  grind

/-- Scalar composition for coefficients of I+cK when K² = 2 K. -/
theorem gate_composition (s t : R) :
    1+2*(s+t+2*s*t) = (1+2*s)*(1+2*t) := by
  grind

end SpinTwo.Gate

#print axioms SpinTwo.Gate.multiplicity
#print axioms SpinTwo.Gate.raising
#print axioms SpinTwo.Gate.turn
#print axioms SpinTwo.Gate.seam
#print axioms SpinTwo.Gate.heat_form
#print axioms SpinTwo.Gate.swap_form
