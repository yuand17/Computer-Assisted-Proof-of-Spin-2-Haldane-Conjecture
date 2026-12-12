import SpinBridge
import SpinPressure

/-! A conditional statement about the concrete periodic spin-two matrix.
No physical premise below is declared as an axiom. In particular this file
does not assert SectorData, MomentLimit, the trial enclosures, or the
finite and one-step purity estimates for that matrix. -/
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

namespace SpinTwo.Chain
open Filter Topology
noncomputable section

@[irreducible] def Z (N : ℕ) (T : ℝ) : ℝ :=
  if h : 4 ≤ N then ∑ i, Real.exp (-T*shifted h i) else 0

def corner (w : ℕ) (T : ℝ) : ℝ :=
  min (Z (2*w) (2*T) / (Z (2*w) T)^2) (Z (2*w) (2*T) / (Z w (2*T))^2)

/-- The table energies must be attached to the concrete eigenvalues.
Long-ring records use the older energy zero, and short records use K. -/
def RawLong (N : ℕ) (h : 4 ≤ N) (z : Long.Spectrum) : Prop :=
  ∀ p ∈ z, 0 ≤ p.2 ∧ ∃ i, p.1 + Long.shift N = shifted h i

theorem attach_long {x : ℤ → ℝ} {gap : ℕ → ℝ} (sector : SectorData x gap)
    {N : ℕ} (size : 4 ≤ N) (even : N%2 = 0)
    {z : Long.Spectrum} (raw : RawLong N size z) :
    Long.Support N (x N) z := by
  obtain ⟨g,ground,_,sep⟩ := tied_minimum sector _ size even
  intro p hp
  obtain ⟨w,i,hi⟩ := raw p hp
  refine ⟨w, ?_⟩
  rw [hi,ground]
  by_cases eq : i = g
  · exact Or.inl (congrArg _ eq)
  · exact Or.inr (sep i eq)

/-- Exactly which finite observations and pressure reductions are supplied. -/
structure Measurements (x : ℤ → ℝ) : Prop where
  seed : (476124821542906 : ℝ)/10^14-4795/1000 < x 10/10
  relay : (∀ r ∈ Data.runA, RawRow r) ∨ (∀ r ∈ Data.runB, RawRow r)
  at224 : ∃ z, RawLong 224 (by decide) z ∧ Long.Measured224 z
  at312 : ∃ z, RawLong 312 (by decide) z ∧ Long.Measured312 z
  upperTrial : ∃ (a : ℕ → ℝ) (L : ℝ), L ≤ 0 ∧ Tendsto a atTop (𝓝 L) ∧
    ∀ k : ℕ, let n : ℤ := 2498 + 2*k; x n/n ≤ a k
  pressure : ∃ (m₀ m₁ m₂ : ℝ) (scalar : ℝ → Prop),
    m₀ ≤ 2.06297690 ∧ 2.09653454 ≤ m₁ ∧ m₂ ≤ 2.13083802 ∧
    ((¬ ∃ v, scalar v ∧ 0.966 < v ∧ v < 1.0182) →
      0 ≤ m₂-(1.0182+0.966)*m₁+1.0182*0.966*m₀) ∧
    ∀ v, scalar v → 0.966 < v → v < 1.0182 → Pressure.den*Z 224 8 ≤ Pressure.f (v^8)

theorem four_inputs {x : ℤ → ℝ} {gap : ℕ → ℝ} (sector : SectorData x gap)
    (limit : MomentLimit) (data : Measurements x) :
    Z 224 8 < 67.3 ∧ -0.00132 < x 224 ∧ -0.000261 < x 312 ∧ x 2496 ≤ 0 := by
  have mono := density sector limit
  obtain ⟨z,sz,mz⟩ := data.at224
  obtain ⟨w,sw,mw⟩ := data.at312
  have h224 := attach_long sector (by decide) (by decide) sz
  have h312 := attach_long sector (by decide) (by decide) sw
  norm_num only [Nat.cast_ofNat] at h224 h312
  have inputs := data.relay.imp
    (fun a r hr => attach_row sector (a r hr)) (fun b r hr => attach_row sector (b r hr))
  have energies := Long.energy_inputs mono data.seed inputs h224 h312 mz mw
  obtain ⟨a,L,l,converges,trial⟩ := data.upperTrial
  obtain ⟨_,_,_,scalar,z,o,t,spec,wind⟩ := data.pressure
  exact ⟨Pressure.warm (F := Z 224 8) scalar z o t spec wind, energies.1, energies.2,
    Long.last_input mono l converges trial⟩

/-- What remains of the finite iteration. It must reach a certified corner
and cover the finite window between the elementary bound and that corner. -/
def FiniteIteration (x : ℤ → ℝ) (gap : ℕ → ℝ) : Prop :=
  Z 224 8 < 67.3 → -0.00132 < x 224 → -0.000261 < x 312 → x 2496 ≤ 0 →
  ∃ (w : ℕ) (T : ℝ), 2000 ≤ w ∧ w%2 = 0 ∧ 0 < T ∧ T < 43400 ∧
    Tail.P 0.001 ≤ corner w T ∧
    ∀ L : ℕ, 12400 ≤ L → L%2 = 0 → L < 2*w → 1/6200 < gap L

/-- Conditional gap on the full matrix, with a single strict margin.
All five hypothesis groups must be discharged before claiming a theorem
for the model. The state indices label the eigenbasis with multiplicity. -/
theorem periodic_of_inputs {x : ℤ → ℝ} {gap : ℕ → ℝ}
    (sector : SectorData x gap)
    (limit : MomentLimit)
    (data : Measurements x)
    (finite : FiniteIteration x gap)
    (localBounds : Tail.LocalBounds gap corner) :
    ∃ c : ℝ, 1/6200 < c ∧ ∀ (N : ℕ) (h : 4 ≤ N), N%2 = 0 →
      ∃ g : State N, ∀ i : State N, i ≠ g → energy h g + c ≤ energy h i := by
  obtain ⟨heat,e224,e312,last⟩ := four_inputs sector limit data
  obtain ⟨w,T,hw,even,pos,cap,init,mid⟩ := finite heat e224 e312 last
  obtain ⟨c,hc,lower⟩ := Tail.uniform localBounds hw even pos cap init (fixed sector) mid
  refine ⟨c,hc,?_⟩
  intro N hn he
  obtain ⟨m,_,matchE,_,matchGap⟩ := sector N hn he
  refine ⟨m.g,?_⟩
  intro i hi
  have b := lower N hn he
  rw [matchGap] at b
  rw [← matchE]
  linarith only [b,(Physical.full_gap m).2.1 i hi]

end
end SpinTwo.Chain
#print axioms SpinTwo.Chain.four_inputs
#print axioms SpinTwo.Chain.periodic_of_inputs
