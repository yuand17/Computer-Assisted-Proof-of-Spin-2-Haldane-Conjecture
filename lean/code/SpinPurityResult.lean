import SpinThermal

/-! A second entry point for certifications of partition functions.
Neither the finite continuation nor the two one-step estimates take
a spectral gap as an input. They remain to be proved for the actual Z. -/
namespace SpinTwo.Chain
open Real
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

/-- Each certified run supplies a time at its last width. It may use a
different temperature at each even length in the intermediate window. -/
def reached (w : ℕ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ T < 43400 ∧ Tail.P 0.001 ≤ corner w T ∧
    ∀ L : ℕ, 12400 ≤ L → L%2 = 0 → L < 2*w →
      ∃ t : ℝ, 0 < t ∧ Tail.P (3*exp (-(t/6200))) < thermal L t

/-- Success at one of three doubling steps is compulsory. Equality is
assigned to the branch that starts, so no threshold case falls through. -/
theorem three_starts {x : ℤ → ℝ} (start : -0.000261 < x 312) (last : x 2496 ≤ 0) :
    x 624 - 2*x 312 ≤ 0.000392 ∨
    (0.000392 < x 624 - 2*x 312 ∧ x 1248 - 2*x 624 ≤ 0.000210) ∨
    (0.000392 < x 624 - 2*x 312 ∧ 0.000210 < x 1248 - 2*x 624 ∧
      x 2496 - 2*x 1248 ≤ 0.000100) := by
  by_cases a : x 624 - 2*x 312 ≤ 0.000392
  · exact Or.inl a
  right
  by_cases b : x 1248 - 2*x 624 ≤ 0.000210
  · exact Or.inl ⟨lt_of_not_ge a,b⟩
  exact Or.inr ⟨lt_of_not_ge a,lt_of_not_ge b,by linarith⟩

/-- These three implications, including the real interval estimates,
remain to be proved for the run endpoints recorded in check_rate.log. -/
def FinitePurities (x : ℤ → ℝ) : Prop :=
  Z 224 8 < 67.3 → -0.00132 < x 224 → -0.000261 < x 312 → x 2496 ≤ 0 →
    (x 624 - 2*x 312 ≤ 0.000392 → reached 15016) ∧
    (0.000392 < x 624 - 2*x 312 → x 1248 - 2*x 624 ≤ 0.000210 → reached 15764) ∧
    (0.000392 < x 624 - 2*x 312 → 0.000210 < x 1248 - 2*x 624 →
      x 2496 - 2*x 1248 ≤ 0.000100 → reached 15940)

/-- The simultaneous and one-sided extensions concern only the
partition function. No current or future spectral gap occurs here. -/
structure TailPurities : Prop where
  grow : ∀ (w : ℕ) (T q : ℝ), 2000 ≤ w → w%2 = 0 → 0 < T →
    0 < q → q ≤ 0.1 → Tail.P q ≤ corner w T →
    ∃ v : ℝ, 0 < v ∧ Tail.crossed q (2/w) ≤ Tail.P v ∧
      Tail.P (Tail.nextQ v (2/w)) ≤ corner (w+2) ((1+2/w)*T)
  wide : ∀ (w : ℕ) (T q : ℝ), 2000 ≤ w → w%2 = 0 →
    0 < T → 0 < q → q ≤ 0.1 → Tail.P q ≤ corner w T →
    Tail.crossed q (1/w) ≤ thermal (2*w+2) T

variable {x : ℤ → ℝ} {gap : ℕ → ℝ}

theorem finite_of_purities (sector : SectorData x gap) (finite : FinitePurities x) :
    FiniteIteration x gap := by
  intro warm a b c
  obtain ⟨run1,run2,run3⟩ := finite warm a b c
  have someRun : ∃ w, 2000 ≤ w ∧ w%2 = 0 ∧ reached w := by
    rcases three_starts b c with h | ⟨h,k⟩ | ⟨h,k,l⟩
    · exact ⟨15016,by decide,by decide,run1 h⟩
    · exact ⟨15764,by decide,by decide,run2 h k⟩
    · exact ⟨15940,by decide,by decide,run3 h k l⟩
  obtain ⟨w,size,even,T,time,budget,corner0,cover⟩ := someRun
  refine ⟨w,T,size,even,time,budget,corner0,?_⟩
  intro L low ev high
  obtain ⟨t,pos,h⟩ := cover L low ev high
  exact finite_gap sector (by omega) ev pos h

theorem local_of_purities (sector : SectorData x gap) (steps : TailPurities) :
    Tail.LocalBounds gap corner := by
  refine ⟨steps.grow,?_⟩
  intro w L T q size even which time hq small ready
  have below : Tail.crossed q (((L:ℝ)-2*w)/(2*w)) ≤ thermal L T := by
    rcases which with rfl | rfl
    · have atZero : Tail.crossed q 0 = Tail.P q := by
        unfold Tail.crossed Tail.P
        simp
      push_cast
      rw [sub_self, zero_div, atZero]
      exact ready.trans (min_le_left _ _)
    · have wn : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      push_cast
      rw [show ((2:ℝ)*w+2-2*w)/(2*w) = 1/w by field_simp; ring]
      exact steps.wide w T q size even time hq small ready
  have large : 4 ≤ L := by omega
  have ev : L%2 = 0 := by omega
  let v := 3*exp (-(T*gap L))
  have pos : 0 < v := by unfold v; positivity
  exact ⟨v,pos,below.trans (thermal_cap sector large ev time pos.le le_rfl),le_rfl⟩

/-- The conclusion concerns the concrete spin-two matrix and its entire
spectrum, counted with multiplicity. The five arguments explicitly delimit
the missing physical constructions and certification of actual trace bounds. -/
theorem periodic_of_purities (sector : SectorData x gap)
    (limit : MomentLimit) (data : Measurements x)
    (finite : FinitePurities x) (steps : TailPurities) :
    ∃ c : ℝ, 1/6200 < c ∧ ∀ (N : ℕ) (h : 4 ≤ N), N%2 = 0 →
      ∃ g : State N, ∀ i : State N, i ≠ g → energy h g + c ≤ energy h i :=
  periodic_of_inputs sector limit data
    (finite_of_purities sector finite) (local_of_purities sector steps)

end
end SpinTwo.Chain
#print axioms SpinTwo.Chain.three_starts
#print axioms SpinTwo.Chain.finite_of_purities
#print axioms SpinTwo.Chain.local_of_purities
#print axioms SpinTwo.Chain.periodic_of_purities
