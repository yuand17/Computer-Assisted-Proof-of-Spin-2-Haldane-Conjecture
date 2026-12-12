import SpinRelay

/-! The main long-ring signs from the outward print intervals in logs/long.log.
The energy in the table is shifted by the old kappa. The spectral endpoint
is tested after adding N*(K-kappa). The trial filter is squared in the weights. -/
namespace SpinTwo.Long
open SpinTwo.Data
noncomputable section

abbrev Spectrum := List (ℝ × ℝ)

def shift (n : ℝ) : ℝ := n*(4.76124821542906-4.76124819623059)

def moment (j : ℕ) : Spectrum → ℝ
  | [] => 0
  | (e,w)::zs => w * e^j + moment j zs

def filtered (s t : ℝ) (z : Spectrum) : Spectrum :=
  z.map fun p => (p.1+s, p.2*(1-t*p.1)^2)

def polynomial (z : Spectrum) (s t d y : ℝ) : ℝ :=
  B (moment 0 z-2*t*moment 1 z+t^2*moment 2 z)
    (moment 1 z-2*t*moment 2 z+t^2*moment 3 z)
    (moment 2 z-2*t*moment 3 z+t^2*moment 4 z) d (y-s)

set_option maxHeartbeats 1200000 in
theorem expand (s t d y : ℝ) (z : Spectrum) :
    polynomial z s t d y = B (mass (filtered s t z)) (firstMoment (filtered s t z))
      (secondMoment (filtered s t z)) d y := by
  induction z with
  | nil => simp [polynomial, moment, B, filtered, mass, firstMoment, secondMoment]
  | cons p rest ih =>
    rcases p with ⟨e,w⟩
    simp only [polynomial, moment, B, filtered, List.map_cons, mass,
      firstMoment, secondMoment] at ih ⊢
    linear_combination ih

def Support (n x : ℝ) (z : Spectrum) : Prop :=
  ∀ p ∈ z, 0 ≤ p.2 ∧ (p.1+shift n = x ∨ x + 2/n ≤ p.1+shift n)

theorem apply_signs {n x l u : ℝ} {z : Spectrum} (pos : 0 < n)
    (hs : Support n x z) (start : l ≤ x) (t : ℝ)
    (signs : polynomial z (shift n) t (2/n) l < 0 ∧
             polynomial z (shift n) t (2/n) u < 0) :
    u < x := by
  rw [expand, expand] at signs
  apply two_endpoints (filtered (shift n) t z) (by positivity : 0 < (2:ℝ)/n)
    _ start signs.1 signs.2
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ⟨mul_nonneg (hs q hq).1 (sq_nonneg _), (hs q hq).2⟩

def Measured224 (z : Spectrum) : Prop :=
  (1.01751789990749792999936 ≤ moment 0 z ∧ moment 0 z ≤ 1.01751789991104386430588) ∧
  (-0.00059888230223755125474 ≤ moment 1 z ∧ moment 1 z ≤ -0.00059888115678471037391) ∧
  (0.00000609882454324227988 ≤ moment 2 z ∧ moment 2 z ≤ 0.00000646569597374463752)

def Measured312 (z : Spectrum) : Prop :=
  (1.00210603901824753534249 ≤ moment 0 z ∧ moment 0 z ≤ 1.00210603901824763703416) ∧
  (-0.00008897575530702044509 ≤ moment 1 z ∧ moment 1 z ≤ -0.00008897575530414117444) ∧
  (0.00000811011709813047217 ≤ moment 2 z ∧ moment 2 z ≤ 0.00000811011754393954999) ∧
  (0.00011444320710907318593 ≤ moment 3 z ∧ moment 3 z ≤ 0.00011456252935037109881) ∧
  (0.00186481027030896747611 ≤ moment 4 z ∧ moment 4 z ≤ 0.00187260703563453693572)

set_option maxHeartbeats 1000000 in
theorem signs224 {z : Spectrum} (m : Measured224 z) :
    polynomial z (shift 224) 0 (2/224) (-8288/1000000) < 0 ∧
    polynomial z (shift 224) 0 (2/224) (-0.00132) < 0 := by
  unfold Measured224 at m
  unfold polynomial shift B
  constructor <;> linarith only [m]

set_option maxHeartbeats 1500000 in
theorem signs312 {z : Spectrum} (m : Measured312 z) :
    polynomial z (shift 312) 0.0612 (2/312) (-1287/700000) < 0 ∧
    polynomial z (shift 312) 0.0612 (2/312) (-0.000261) < -1495/10^12 := by
  unfold Measured312 at m
  unfold polynomial shift B
  constructor <;> linarith only [m]

theorem energy_inputs {x : ℤ → ℝ} (mono : MonotoneDensity x)
    (seed : (476124821542906 : ℝ)/10^14 - 4795/1000 < x 10 / 10)
    (physical : (∀ r ∈ runA, ValidRow x r) ∨ (∀ r ∈ runB, ValidRow x r))
    {z w : Spectrum} (sz : Support 224 (x 224) z) (sw : Support 312 (x 312) w)
    (mz : Measured224 z) (mw : Measured312 w) :
    -0.00132 < x 224 ∧ -0.000261 < x 312 := by
  have incoming := incoming_224 mono seed physical
  have e := apply_signs (by norm_num) sz incoming.le 0 (signs224 mz)
  have tm := mono 224 312 (by decide) (by decide) (by decide) (by decide)
  norm_num at tm
  have l : -(1287:ℝ)/700000 ≤ x 312 := by linarith
  have pair := signs312 mw
  exact ⟨e, apply_signs (by norm_num) sw l 0.0612
    ⟨pair.1, pair.2.trans (by norm_num)⟩⟩

open Filter Topology in
/-- A trial upper density at larger even sizes tending to a nonpositive
limit suffices. The limit is not inferred from a finite list of observations. -/
theorem last_input {x : ℤ → ℝ} (mono : MonotoneDensity x)
    {a : ℕ → ℝ} {L : ℝ} (hL : L ≤ 0)
    (limit : Tendsto a atTop (𝓝 L))
    (trial : ∀ k : ℕ, let n : ℤ := 2498 + 2*k; x n / n ≤ a k) :
    x 2496 ≤ 0 := by
  have bound (k : ℕ) : x 2496 / (2496:ℝ) ≤ a k := by
    have h := mono 2496 (2498+2*k) (by decide) (by decide) (by omega) (by omega)
    norm_num at h
    have t := trial k
    dsimp only at t
    push_cast at t
    exact h.trans t
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds limit
    (Eventually.of_forall bound)
  linarith
end
end SpinTwo.Long
#print axioms SpinTwo.Long.expand
#print axioms SpinTwo.Long.signs312
#print axioms SpinTwo.Long.energy_inputs
#print axioms SpinTwo.Long.last_input
