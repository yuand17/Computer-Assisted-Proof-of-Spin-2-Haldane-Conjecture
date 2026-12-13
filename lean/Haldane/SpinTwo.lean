import Haldane.Uniform

/-!
# Specialization to a full spin-two energy list

`E n i` is in physical units. Only the first 5^n entries (starting at 0)
are used, with multiplicity. The theorem assumes the physical ordering
and the spatial trace representation, but derives the thermal axis from
the finite sum itself. No thermodynamic-limit state enters the statement.
-/
noncomputable section
namespace Haldane.SpinTwo
open Real

abbrev Levels := ℕ → ℕ → ℝ

def K : ℝ := 4.76124821542906

def shiftedTrace (J : ℝ) (E : Levels) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (5^n), exp (-t * (E n i / J + n*K))

def data (J : ℝ) (E : Levels) : Data where
  F := shiftedTrace J E
  a n := -(E n 0 / J) - n*K
  gap n := (E n 1 - E n 0) / J

/-- The lower comparison at each fixed size and the degeneracy of the
first excited level. Higher levels need not be sorted among themselves. -/
structure PhysicalOrder (J : ℝ) (E : Levels) : Prop where
  floor : ∀ {n}, RingSize n → 2*J / (n : ℝ) ≤ E n 1 - E n 0
  leastExcited : ∀ {n i : ℕ}, RingSize n → 1 ≤ i → i < 5^n → E n 1 ≤ E n i
  second : ∀ {n}, RingSize n → E n 2 = E n 1
  third : ∀ {n}, RingSize n → E n 3 = E n 1

/-- At fixed time the same transfer moduli must represent every even ring.
The leading one is separated from the tail in the sum. -/
structure SpaceTrace (J : ℝ) (E : Levels) where
  rho : ℝ → ℝ
  tail : ℝ → TripleTail
  positive : ∀ {t}, 0 < t → 0 < rho t
  largest : ∀ {t}, 0 < t → (tail t).w 0 ≤ rho t
  trace : ∀ {n t}, RingSize n → 0 < t →
    HasSum (fun i => (tail t).w i ^ n) (shiftedTrace J E n t - rho t ^ n)

variable {J : ℝ} {E : Levels}

private def atom (J : ℝ) (E : Levels) (n i : ℕ) : ℝ :=
  if i < 5^n - 1 then exp (-((E n (i+1) - E n 0) / J)) else 0

private theorem dim {n : ℕ} (hn : RingSize n) : 3 < 5^n - 1 := by
  have : 5^4 ≤ (5:ℕ)^n := Nat.pow_le_pow_right (by decide) hn.1
  omega

open scoped Classical in
private def thermalTail (hJ : 0 < J) (h : PhysicalOrder J E) (n : ℕ) : TripleTail :=
  if hn : RingSize n then
    { w := atom J E n
      nonneg := fun i => by unfold atom; split <;> positivity
      top := fun i => by
        have hd := dim hn
        unfold atom
        rw [ite_eq_left (by omega : 0 < 5^n - 1)]
        split
        · exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
            (sub_le_sub (h.leastExcited hn (by omega) (by omega)) le_rfl) hJ.le))
        · exact (exp_pos _).le
      second := by
        have hd := dim hn
        simp [atom, show 1 < 5^n-1 by omega, show 0 < 5^n-1 by omega, h.second hn]
      third := by
        have hd := dim hn
        simp [atom, show 2 < 5^n-1 by omega, show 0 < 5^n-1 by omega, h.third hn] }
  else
    ⟨fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, rfl, rfl⟩

private theorem thermal_sum (hJ : 0 < J) (h : PhysicalOrder J E)
    {n : ℕ} {t : ℝ} (hn : RingSize n) (ht : 0 < t) :
    HasSum (fun i => (thermalTail hJ h n).w i ^ t)
      ((data J E).F n t / exp (t * (data J E).a n) - 1) := by
  let f (i : ℕ) := exp (-t * (E n i / J + n*K))
  let a := -(E n 0 / J) - n*K
  have head : f 0 = exp (t*a) := by unfold f a; congr 1; ring
  have split : shiftedTrace J E n t = (∑ i ∈ Finset.range (5^n-1), f (i+1)) + f 0 := by
    have hr := Finset.sum_range_succ' f (5^n-1)
    rw [Nat.sub_add_cancel (Nat.one_le_pow n 5 (by decide))] at hr
    exact hr
  change HasSum _ (shiftedTrace J E n t / exp (t*a) - 1)
  rw [split, head, add_div, div_self (exp_pos _).ne', add_sub_cancel_right,
    div_eq_mul_inv, Finset.sum_mul]
  simp only [thermalTail, dite_eq_left hn]
  have hsum : HasSum (fun i => atom J E n i ^ t)
      (∑ i ∈ Finset.range (5^n-1), atom J E n i ^ t) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [atom, ite_eq_right hi, zero_rpow ht.ne']
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [atom, ite_eq_left (Finset.mem_range.mp hi), ← Real.exp_mul]
  unfold f a
  rw [← div_eq_mul_inv, ← exp_sub]
  congr 1
  ring

private theorem fixed_floor (hJ : 0 < J) (h : PhysicalOrder J E) {n : ℕ}
    (hn : RingSize n) : 2 / (n : ℝ) ≤ (data J E).gap n := by
  change 2 / (n:ℝ) ≤ (E n 1 - E n 0) / J
  rw [le_div_iff₀ hJ, div_mul_eq_mul_div]
  exact h.floor hn

def spectra (hJ : 0 < J) (h : PhysicalOrder J E) (s : SpaceTrace J E) :
    Spectra (data J E) where
  floor := fixed_floor hJ h
  gap_nonneg hn := (div_nonneg (by norm_num) hn.pos.le).trans (fixed_floor hJ h hn)
  thermal := thermalTail hJ h
  thermal_first := by
    intro n hn
    have hd := dim hn
    simp only [thermalTail, dite_eq_left hn, atom, ite_eq_left (by omega : 0 < 5^n-1),
      Nat.zero_add, data]
  thermal_trace := thermal_sum hJ h
  rho := s.rho
  spatial := s.tail
  rho_pos := s.positive
  spatial_top := s.largest
  spatial_trace := s.trace

/-- The recursive implication in physical units, with a strict margin
uniform over the complete set of even periodic lengths. -/
theorem periodic_gap (hJ : 0 < J) (h : PhysicalOrder J E) (s : SpaceTrace J E)
    (I : Inputs (data J E)) :
    J/6200 < sInf ((fun n => E n 1 - E n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}) := by
  obtain ⟨b, hb, hall⟩ := uniform_margin (spectra hJ h s) I
  have hJb : J/6200 < b*J := by
    simpa only [div_mul_eq_mul_div, one_mul] using mul_lt_mul_of_pos_right hb hJ
  refine hJb.trans_le (le_csInf ⟨E 4 1 - E 4 0, 4, ?_, rfl⟩ ?_)
  · norm_num [Nat.even_iff]
  · rintro _ ⟨n, hn, rfl⟩
    exact (le_div_iff₀ hJ).mp (hall n hn)

end Haldane.SpinTwo
