import SpinOrdering
import SpinReflection

/-! Explicit interface from the physical reflection and spin-sector
hypotheses to the full gap and one trial-state energy bound. -/
namespace SpinTwo.Physical

/-- The two fields in each cut and all spin identifications must be
supplied by the physical model. E, fieldEnergy and trial are in units J=1.
The same scalar shift may be included in every energy. -/
structure Model (ι X : Type) where
  N : ℝ
  positive : 0 < N
  E : ι → ℝ
  g : ι
  one : ℝ
  neutral : ℝ
  triplet : Fin 3 → ι
  distinct : Function.Injective triplet
  levels : ∀ i, E (triplet i) = one
  /-- Neutral competitors and states in nontrivial multiplets. -/
  split : ∀ i, i ≠ g → neutral ≤ E i ∨ one ≤ E i
  /-- Zero-charge specialization of the two-row inequality after spin reversal. -/
  ordered : Real.exp (-neutral)^2 ≤ Real.exp (-one)*Real.exp (-one)
  fieldEnergy : X → ℝ
  zero : X
  atZero : fieldEnergy zero = E g
  support : X → ℕ
  vanish : ∀ x, support x = 0 → x = zero
  attains : ∃ x, ∀ y, fieldEnergy x ≤ fieldEnergy y
  cut : ∀ x, 0 < support x → ∃ p q,
    fieldEnergy p + fieldEnergy q ≤ 2*fieldEnergy x ∧ support p + support q < 2*support x
  constantField : ∀ b : ℝ, ∃ y, fieldEnergy y ≤ one - 2*b*1 + N*b^2/2

variable {ι X : Type} (m : Model ι X)

theorem magnetic_gap : m.E m.g + 2/m.N ≤ m.one := by
  have min := Reflection.zero_field_min m.fieldEnergy m.support m.zero
    m.vanish m.attains m.cut
  have h := Reflection.magnetic (w := 1) (E₀ := m.E m.g) (Ew := m.one) m.positive
    (fun b => by
      obtain ⟨y,hy⟩ := m.constantField b
      rw [← m.atZero]
      exact (min y).trans hy)
  simpa using h

/-- No excited singlet can be below the triplet. Degeneracy at the first
excited energy is allowed. The three witnesses are distinct. -/
theorem full_gap :
    m.E m.g + 2/m.N ≤ m.one ∧
    (∀ i, i ≠ m.g → m.one ≤ m.E i) ∧
    ∃ f : Fin 3 → ι, Function.Injective f ∧ ∀ j, f j ≠ m.g ∧ m.E (f j) = m.one := by
  have h := magnetic_gap m
  have noSinglet : m.one ≤ m.neutral := by
    linarith only [Order.heat_energy m.ordered]
  refine ⟨h, ?_, m.triplet, m.distinct, ?_⟩
  · intro i hi
    exact (m.split i hi).elim (fun g => noSinglet.trans g) id
  · intro j
    refine ⟨?_, m.levels j⟩
    intro eq
    have lev := m.levels j
    rw [eq] at lev
    have hn := m.positive
    linarith [show 0 < 2/m.N by positivity]

theorem ground_unique (i : ι) (hi : i ≠ m.g) : m.E m.g < m.E i := by
  obtain ⟨h, h', _⟩ := full_gap m
  have hn := m.positive
  linarith [h' i hi, show 0 < 2/m.N by positivity]

/-- Application of the endpoint argument to a list supported on physical
eigenvalues. The sign tests remain independent, explicit hypotheses. -/
theorem trial_bound (trial : List (ℝ × ℝ)) (l u : ℝ)
    (weights : ∀ p ∈ trial, 0 ≤ p.2 ∧ ∃ i, p.1 = m.E i)
    (incoming : l ≤ m.E m.g)
    (left : B (mass trial) (firstMoment trial) (secondMoment trial) (2/m.N) l < 0)
    (right : B (mass trial) (firstMoment trial) (secondMoment trial) (2/m.N) u < 0) :
    u < m.E m.g := by
  have hn := m.positive
  apply two_endpoints trial (by positivity : 0 < 2/m.N) _ incoming left right
  intro p hp
  obtain ⟨hw,i,hi⟩ := weights p hp
  refine ⟨hw, ?_⟩
  rw [hi]
  by_cases e : i = m.g
  · exact Or.inl (congrArg m.E e)
  · exact Or.inr ((magnetic_gap m).trans ((full_gap m).2.1 i e))

end SpinTwo.Physical
#print axioms SpinTwo.Physical.full_gap
#print axioms SpinTwo.Physical.ground_unique
#print axioms SpinTwo.Physical.trial_bound
