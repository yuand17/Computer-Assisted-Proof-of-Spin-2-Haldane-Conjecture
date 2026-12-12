import Init

/-!
# Four analytic implications in the spin-two periodic gap argument

The pair (E,w) stands for an eigenvalue of the shifted Hamiltonian
and the squared length of the trial vector in its eigenspace.
Weights need not sum to one. The gap d is 2/N in the ring application.
The proofs use no division in R and work over linearly ordered commutative rings.
-/

namespace SpinTwo
open Lean.Grind

variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- Raw moments of degree zero, one and two. -/
def mass : List (R × R) → R
  | [] => 0
  | (_, w) :: rest => w + mass rest

def firstMoment : List (R × R) → R
  | [] => 0
  | (e, w) :: rest => w * e + firstMoment rest

def secondMoment : List (R × R) → R
  | [] => 0
  | (e, w) :: rest => w * e * e + secondMoment rest

/-- The polynomial evaluated by the finite certificate. -/
def B (m₀ m₁ m₂ d y : R) : R :=
  m₂ - (2*y + d)*m₁ + y*(y+d)*m₀

/-- A quadratic with nonnegative leading coefficient lies above each tangent. -/
theorem tangent (m₀ m₁ m₂ d x y : R) (hm : 0 ≤ m₀) :
    B m₀ m₁ m₂ d x + (y-x)*((2*x+d)*m₀-2*m₁) ≤ B m₀ m₁ m₂ d y := by
  have sq : 0 ≤ (y-x)*(y-x) := by
    by_cases h : 0 ≤ y-x
    · exact OrderedRing.mul_nonneg h h
    · have hn : y-x ≤ 0 := by grind
      exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos hn hn
  have remainder := OrderedRing.mul_nonneg sq hm
  unfold B
  grind

/-- If a nonnegative value is already known to be past the left endpoint,
two strict negative tests place it strictly past the right endpoint. -/
theorem exclude_interval {m₀ m₁ m₂ d x l u : R}
    (hm : 0 ≤ m₀) (hx : 0 ≤ B m₀ m₁ m₂ d x) (hl : l ≤ x)
    (left : B m₀ m₁ m₂ d l < 0) (right : B m₀ m₁ m₂ d u < 0) :
    u < x := by
  by_cases h : 0 ≤ (2*x+d)*m₀-2*m₁
  · by_cases finished : u < x
    · exact finished
    · have hu : 0 ≤ u-x := by grind
      have prod := OrderedRing.mul_nonneg hu h
      have bound := tangent m₀ m₁ m₂ d x u hm
      grind
  · have hs : (2*x+d)*m₀-2*m₁ ≤ 0 := by grind
    have hleft : l-x ≤ 0 := by grind
    have prod := OrderedRing.mul_nonneg_of_nonpos_of_nonpos hleft hs
    have bound := tangent m₀ m₁ m₂ d x l hm
    grind

/-- Each eigenvalue either is the ground energy or is separated by d.
This statement is about the full spectral support of the trial state. -/
theorem spectral_nonneg (z : List (R × R)) (x d : R) (hd : 0 < d)
    (support : ∀ p ∈ z, 0 ≤ p.2 ∧ (p.1 = x ∨ x + d ≤ p.1)) :
    0 ≤ mass z ∧ 0 ≤ B (mass z) (firstMoment z) (secondMoment z) d x := by
  induction z with
  | nil => simp only [mass, firstMoment, secondMoment, B]; grind
  | cons p rest ih =>
    obtain ⟨e, w⟩ := p
    have h : 0 ≤ w ∧ (e = x ∨ x + d ≤ e) :=
      support (e,w) (List.mem_cons_self ..)
    have tail := ih (fun q hq => support q (List.mem_cons_of_mem _ hq))
    have factor : 0 ≤ (e-x)*(e-x-d) := by
      rcases h.2 with he | he
      · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
      · exact OrderedRing.mul_nonneg (by grind) (by grind)
    have term := OrderedRing.mul_nonneg h.1 factor
    simp only [mass, firstMoment, secondMoment, B] at tail ⊢
    grind

/-- The analytic implication used at every step of the energy sequence. -/
theorem two_endpoints (z : List (R × R)) {x d l u : R} (hd : 0 < d)
    (support : ∀ p ∈ z, 0 ≤ p.2 ∧ (p.1 = x ∨ x + d ≤ p.1))
    (incoming : l ≤ x)
    (left : B (mass z) (firstMoment z) (secondMoment z) d l < 0)
    (right : B (mass z) (firstMoment z) (secondMoment z) d u < 0) :
    u < x := by
  obtain ⟨hm, hx⟩ := spectral_nonneg z x d hd support
  exact exclude_interval hm hx incoming left right

/-! ## Purity with three equal largest excited weights

A normalized finite list is written (x,t,t,t,rest), with x its largest
weight and t the largest tail weight. This formulation permits ties at t.
It uses the multiplicity hypothesis, without trying to prove it for a model.
-/

def total : List R → R
  | [] => 0
  | p :: ps => p + total ps

def squares : List R → R
  | [] => 0
  | p :: ps => p*p + squares ps

/-- Bound the second moment of a nonnegative list by its cap times its mass. -/
theorem squares_cap (ps : List R) (t : R)
    (cap : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ t) :
    0 ≤ total ps ∧ squares ps ≤ t * total ps := by
  induction ps with
  | nil => simp only [total, squares]; grind
  | cons p ps ih =>
    have hp := cap p (List.mem_cons_self ..)
    have tail := ih (fun q hq => cap q (List.mem_cons_of_mem _ hq))
    have prod := OrderedRing.mul_nonneg hp.1 (show 0 ≤ t-p by grind)
    simp only [total, squares]
    grind

/-- Purity P satisfies P ≤ x and 3 P ≤ 3 x² + (1-x)². -/
theorem purity_bound (rest : List R) {x t : R}
    (ht : 0 ≤ t) (head : t ≤ x)
    (cap : ∀ p ∈ rest, 0 ≤ p ∧ p ≤ t)
    (hn : total (x :: t :: t :: t :: rest) = 1) :
    squares (x :: t :: t :: t :: rest) ≤ x ∧
    3 * squares (x :: t :: t :: t :: rest) ≤ 3*x*x + (1-x)*(1-x) := by
  have tail := squares_cap rest t cap
  simp only [total, squares] at hn ⊢
  have leftover : total rest = 1-x-3*t := by grind
  rw [leftover] at tail
  have pos : 0 ≤ 1-x := by grind
  have a := OrderedRing.mul_nonneg pos (show 0 ≤ x-t by grind)
  have b := OrderedRing.mul_nonneg pos (show 0 ≤ 1-x-3*t by grind)
  grind

/-- Invert the purity comparison on the increasing branch c > 1/4.
The leading probability is at least c and each tail weight is ≤ (1-c)/3. -/
theorem purity_inverse (rest : List R) {x t c : R}
    (ht : 0 ≤ t) (head : t ≤ x)
    (cap : ∀ p ∈ rest, 0 ≤ p ∧ p ≤ t)
    (hn : total (x :: t :: t :: t :: rest) = 1)
    (branch : 1 < 4*c)
    (threshold : 3*c*c + (1-c)*(1-c) ≤ 3 * squares (x :: t :: t :: t :: rest)) :
    c ≤ x ∧ 3*t ≤ 1-c := by
  have bounds := purity_bound rest ht head cap hn
  have pos : 0 < 4*c-1 := by grind
  have square := OrderedRing.mul_pos pos pos
  have hx : 1 < 4*x := by grind
  have hc : c ≤ x := by
    by_cases h : c ≤ x
    · exact h
    · have strict := OrderedRing.mul_pos (show 0 < c-x by grind)
          (show 0 < 4*(c+x)-2 by grind)
      grind
  have nonneg := (squares_cap rest t cap).1
  simp only [total] at hn
  grind

/-! ## Algebraic part of the tail invariant

For the application, r = log (3/q), v = q^(3/4), u = q*r.
The primed symbols describe the next width. We clear denominators:
Phi1000 r v = 1000 * (r - 1.001 - v/2).
The three incoming estimates are hypotheses. This lemma does not use
or establish the differentiation and exponential estimates giving them.
-/

def Phi1000 (r v : R) : R := 1000*r - 1001 - 500*v

/-- The estimates in Section 2 of SLOPE.md imply preservation of the
terminal rate. The new time is j*T. Both rates are specified by products. -/
theorem tail_step {r r' v v' u j T rate rate' : R}
    (lower : 1 ≤ j) (upper : 1000*j ≤ 1001)
    (hv : 0 ≤ v) (control : u ≤ 2*v)
    (log_step : 1000*j*r - j*(1000+650*u)*(j-1) ≤ 1000*r')
    (power_step : 500*v' ≤ 500*v - 810*(j-1)*v)
    (time : 0 < T)
    (old : 1000*T*rate = Phi1000 r v)
    (next : 1000*(j*T)*rate' = Phi1000 r' v') :
    rate ≤ rate' := by
  have hj : 0 < j := by grind
  have a := OrderedRing.mul_nonneg (show 0 ≤ j by grind)
    (show 0 ≤ 2*v-u by grind)
  have b := OrderedRing.mul_nonneg (show 0 ≤ 1001-1000*j by grind) hv
  have gain : 0 ≤ 1001-1000*j+1310*v-650*j*u := by grind
  have slack := OrderedRing.mul_nonneg (show 0 ≤ j-1 by grind) gain
  have step : j * Phi1000 r v ≤ Phi1000 r' v' := by
    unfold Phi1000
    grind
  rw [← old, ← next] at step
  by_cases h : rate ≤ rate'
  · exact h
  · have strict := OrderedRing.mul_pos (OrderedRing.mul_pos hj time)
        (show 0 < rate-rate' by grind)
    grind

/-! ## From a tail invariant to a strict uniform gap

All gaps below are divided by J. The threshold θ is specified without division.
The sequence r k stands for the invariant Φ(q_k) / T_k at width w + 2 k.
The local propagation estimate and crossings are explicit hypotheses.
-/

/-- A finite initial segment of strict bounds admits one common positive slack. -/
theorem finite_prefix (gap : Nat → R) (m : Nat) {θ b : R} (hb : θ < b)
    (small : ∀ L : Nat, 4 ≤ L → L % 2 = 0 → L < m → θ < gap L) :
    ∃ c, θ < c ∧ c ≤ b ∧ ∀ L : Nat, 4 ≤ L → L % 2 = 0 → L < m → c ≤ gap L := by
  induction m with
  | zero =>
    exact ⟨b, hb, by grind, fun _ _ _ h => by omega⟩
  | succ m ih =>
    obtain ⟨c, hc, hcb, old⟩ := ih (fun L l e h => small L l e (by omega))
    by_cases add : 4 ≤ m ∧ m % 2 = 0 ∧ gap m < c
    · have hm := small m add.1 add.2.1 (by omega)
      refine ⟨gap m, hm, by grind, ?_⟩
      intro L hl he h
      by_cases eq : L = m
      · subst L; grind
      · have prev := old L hl he (by omega)
        grind
    · refine ⟨c, hc, hcb, ?_⟩
      intro L hl he h
      by_cases eq : L = m
      · subst L; grind
      · exact old L hl he (by omega)

/-- The crossing at each width includes the next even length.
No representation at odd half-lengths is required. -/
theorem uniform_gap_of_schedule (gap r : Nat → R) (w : Nat) {θ T : R}
    (unit : 6200*θ = 1) (time : 0 < T) (budget : T < 43400)
    (initial : 7 ≤ T*r 0)
    (prefixGap : ∀ L : Nat, 4 ≤ L → L % 2 = 0 → L < 2*w → θ < gap L)
    (advance : ∀ k : Nat, r k ≤ r (k+1))
    (cross : ∀ k : Nat, r k ≤ gap (2*(w+2*k)) ∧ r k ≤ gap (2*(w+2*k)+2)) :
    ∃ c, θ < c ∧ ∀ L : Nat, 4 ≤ L → L % 2 = 0 → c ≤ gap L := by
  have ht : 0 < θ := by grind
  have slack := OrderedRing.mul_pos ht (show 0 < 43400 - T by grind)
  have start : θ < r 0 := by
    by_cases goal : θ < r 0
    · exact goal
    · have prod := OrderedRing.mul_nonneg (show 0 ≤ T by grind)
          (show 0 ≤ θ - r 0 by grind)
      grind
  obtain ⟨c, hc, first, short⟩ := finite_prefix gap (2*w) start prefixGap
  refine ⟨c, hc, ?_⟩
  intro L hl he
  by_cases small : L < 2*w
  · exact short L hl he small
  · have monotone : ∀ k : Nat, c ≤ r k := by
      intro k
      induction k with
      | zero => exact first
      | succ k ih =>
        have step := advance k
        grind
    let k := (L - 2*w) / 4
    have covers : L = 2*(w+2*k) ∨ L = 2*(w+2*k)+2 := by
      dsimp [k]
      omega
    have bound := monotone k
    have pair := cross k
    rcases covers with eq | eq
    · rw [eq]; grind
    · rw [eq]; grind

end SpinTwo

#print axioms SpinTwo.two_endpoints
#print axioms SpinTwo.purity_inverse
#print axioms SpinTwo.tail_step
#print axioms SpinTwo.uniform_gap_of_schedule
