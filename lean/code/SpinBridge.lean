import SpinHamiltonian
import SpinTransfer
import SpinRelay
import SpinRotation
import SpinStability

/-! Identify the sector interface and spatial moment limit with the
concrete chain. Energy shifts are applied to the full spectrum.
The model-dependent facts stated in SectorData and MomentLimit remain open. -/
namespace SpinTwo.Chain
open Filter Topology
noncomputable section

abbrev FieldConfig (N : ℕ) := Fin N → ℝ
def shiftK : ℝ := 4.76124821542906

def shifted {N : ℕ} (h : 4 ≤ N) (i : State N) := energy h i + N*shiftK

/-- x is the shifted total ground energy, gap is in units of J.
Binding to the actual ordered matrix prevents changing spectra between
the small-size estimate, thermal trace and final gap assertion. -/
def SectorData (x : ℤ → ℝ) (gap : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (h : 4 ≤ N), N%2 = 0 →
    ∃ m : Physical.Model (State N) (FieldConfig N),
      m.N = N ∧ m.E = energy h ∧ x N = shifted h m.g ∧ gap N = m.one - m.E m.g

/-- One nonnegative finite approximation per temperature and depth, with
possibly growing dimension. At depth p take square roots of the checkerboard
eigenvalues so that powers are indexed by the full even length. -/
def MomentLimit : Prop :=
  ∀ k : ℕ, 0 < k → ∃ d : ℕ → ℕ, ∃ w : (s : ℕ) → Fin (d s + 1) → ℝ,
    (∀ s i, 0 ≤ w s i) ∧
    ∀ (N : ℕ) (h : 4 ≤ N), N%2 = 0 →
      Tendsto (fun s => ∑ i, w s i ^ N) atTop
        (𝓝 (∑ i, Real.exp (-shifted h i) ^ k))

variable {x : ℤ → ℝ} {gap : ℕ → ℝ}

theorem tied_minimum (sector : SectorData x gap) (N : ℕ) (hn : 4 ≤ N) (he : N%2 = 0) :
    ∃ g, x N = shifted hn g ∧ (∀ i, shifted hn g ≤ shifted hn i) ∧
      ∀ i, i ≠ g → shifted hn g + 2/N ≤ shifted hn i := by
  obtain ⟨m,size,energyEq,ground,_⟩ := sector N hn he
  obtain ⟨mag,other,_⟩ := Physical.full_gap m
  have bound (i : State N) (hi : i ≠ m.g) :
      shifted hn m.g + 2/N ≤ shifted hn i := by
    unfold shifted
    rw [← energyEq, ← size]
    linarith only [mag,other i hi]
  refine ⟨m.g,ground,?_, bound⟩
  intro i
  by_cases h : i = m.g
  · rw [h]
  · linarith only [bound i h, show (0:ℝ) ≤ 2/N by positivity]

theorem fixed (sector : SectorData x gap) (N : ℕ) (hn : 4 ≤ N) (he : N%2 = 0) :
    2/(N:ℝ) ≤ gap N := by
  obtain ⟨m,size,_,_,gapEq⟩ := sector N hn he
  rw [gapEq, ← size]
  linarith only [Physical.magnetic_gap m]

theorem density_nat (sector : SectorData x gap) (limit : MomentLimit)
    {n m : ℕ} (hn : 4 ≤ n) (even : n%2 = 0) (lt : n < m) (even' : m%2 = 0) :
    x n / n ≤ x m / m := by
  have hm : 4 ≤ m := by omega
  obtain ⟨a,ha,low,_⟩ := tied_minimum sector n hn even
  obtain ⟨b,hb,low',_⟩ := tied_minimum sector m hm even'
  have rel (k : ℕ) (hk : 0 < k) :
      (∑ i, Real.exp (-shifted hm i)^k)^n ≤ (∑ i, Real.exp (-shifted hn i)^k)^m := by
    obtain ⟨d,w,pos,h⟩ := limit k hk
    exact Transfer.limit_powers w pos lt.le (h n hn even) (h m hm even')
  have dc := Transfer.density _ _ a b low low' (by omega) (by omega) rel
  rw [ha,hb]
  rw [mul_comm (2:ℝ), mul_comm (2:ℝ), div_mul_eq_div_div, div_mul_eq_div_div] at dc
  linarith

theorem density (sector : SectorData x gap) (limit : MomentLimit) :
    Data.MonotoneDensity x := by
  intro a b ha even h even'
  have r := density_nat sector limit (n := a.toNat) (m := b.toNat)
    (by omega) (by omega) (by omega) (by omega)
  have aa : (a.toNat : ℤ) = a := by omega
  have bb : (b.toNat : ℤ) = b := by omega
  have ar : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast aa
  have br : (b.toNat : ℝ) = (b : ℝ) := by exact_mod_cast bb
  rw [aa,bb,ar,br] at r
  exact r

/-- A physical support condition without presupposing a gap. -/
def RawRow (r : Data.Row) : Prop :=
  ∃ h : 4 ≤ r.n.toNat, r.n.toNat%2 = 0 ∧
    ∃ z : List (ℝ × ℝ), Data.Box r (mass z) (firstMoment z) (secondMoment z) ∧
      ∀ p ∈ z, 0 ≤ p.2 ∧ ∃ i, p.1 = shifted h i

theorem attach_row (sector : SectorData x gap) {r : Data.Row} (h : RawRow r) :
    Data.ValidRow x r := by
  obtain ⟨size,even,z,box,support⟩ := h
  obtain ⟨g,ground,_,separate⟩ := tied_minimum sector _ size even
  have n : (r.n.toNat : ℤ) = r.n := by omega
  have nr : (r.n.toNat : ℝ) = (r.n : ℝ) := by exact_mod_cast n
  rw [n] at ground
  refine ⟨z, box, ?_⟩
  intro p hp
  obtain ⟨hw,i,hi⟩ := support p hp
  refine ⟨hw,?_⟩
  rw [hi, ground, ← nr]
  by_cases e : i = g
  · exact Or.inl (congrArg (shifted size) e)
  · exact Or.inr (separate i e)

end
end SpinTwo.Chain
#print axioms SpinTwo.Chain.density
#print axioms SpinTwo.Chain.attach_row
