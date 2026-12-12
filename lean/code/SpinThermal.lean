import SpinResult

/-! Bound the physical purity by the full Boltzmann mass of the
three lowest excited states. Both traces use the same physical H. -/
namespace SpinTwo.Chain
open Finset Real
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def thermal (N : ℕ) (T : ℝ) := Z N (2*T) / (Z N T)^2

/-- A cap for the squared norm of a probability vector. Three distinct
competitors attain the largest probability outside the chosen ground state.
No nondegeneracy of the first excited energy is assumed. -/
theorem triplet_cap {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (g : ι) (f : Fin 3 → ι) (inj : Function.Injective f)
    {y q : ℝ} (pos : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (top : ∀ i, p i ≤ p g) (cap : ∀ i, i ≠ g → p i ≤ y)
    (attain : ∀ j, f j ≠ g ∧ p (f j) = y)
    (hq : 0 ≤ q) (lo : q*p g ≤ 3*y) :
    ∑ i, p i ^ 2 ≤ Tail.P q := by
  have rest : ∑ i ∈ univ.erase g, p i = 1 - p g := by
    rw [eq_sub_iff_add_eq, sum_erase_add _ p (mem_univ _), norm]
  have triple : 3*y ≤ 1-p g := by
    calc
      3*y = ∑ j : Fin 3, p (f j) := by simp [(show ∀ j, p (f j) = y from fun j => (attain j).2)]
      _ = ∑ i ∈ univ.image f, p i := (sum_image inj.injOn).symm
      _ ≤ ∑ i ∈ univ.erase g, p i := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨j,_,rfl⟩ := mem_image.mp hi
          exact mem_erase.mpr ⟨(attain j).1,mem_univ _⟩
        · exact fun i _ _ => pos i
      _ = _ := rest
  have mass : ∑ i, p i ^ 2 ≤ p g := by
    calc
      _ ≤ ∑ i, p g * p i := sum_le_sum fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (top i) (pos i)
      _ = _ := by rw [← mul_sum, norm, mul_one]
  have bound : ∑ i, p i ^ 2 ≤ (p g)^2 + y*(1-p g) := by
    rw [← sum_erase_add _ (fun i => p i ^ 2) (mem_univ g), add_comm, ← rest, mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun i hi => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (cap i (mem_erase.mp hi).1) (pos i))
  let c := 1/(1+q)
  have head : p g ≤ c := (le_div_iff₀ (by positivity : 0 < 1+q)).mpr (by linarith)
  have nn : 0 ≤ 1-p g := by linarith only [pos (f 0), (attain 0).2, triple]
  have formula : Tail.P q = c^2 + (1-c)^2/3 := by
    unfold c Tail.P
    field_simp
    ring
  rw [formula]
  by_cases small : p g ≤ 1/4
  · linarith only [sq_nonneg (4*c-1),mass,small]
  · have mono : 0 ≤ (c-p g)*(4*(c+p g)-2) := mul_nonneg (sub_nonneg.mpr head) (by linarith)
    linarith only [mono, bound, mul_le_mul_of_nonneg_right triple nn]

variable {x : ℤ → ℝ} {gap : ℕ → ℝ}

theorem Z_pos {N : ℕ} (h : 4 ≤ N) (T : ℝ) : 0 < Z N T := by
  rw [Z, dite_eq_left h]
  exact sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-- Squaring a normalized Boltzmann weight doubles the same temperature
parameter, without changing the energy shift or the multiplicities. -/
theorem thermal_cap (sector : SectorData x gap) {L : ℕ} (size : 4 ≤ L)
    (even : L%2 = 0) {T q : ℝ} (time : 0 < T) (hq : 0 ≤ q)
    (lo : q ≤ 3*exp (-(T*gap L))) : thermal L T ≤ Tail.P q := by
  obtain ⟨m,_,eng,_,sep⟩ := sector L size even
  obtain ⟨_,other,f,inj,mult⟩ := Physical.full_gap m
  let p := fun i => exp (-T*shifted size i) / Z L T
  let y := exp (-T*(m.one + L*shiftK)) / Z L T
  have zp := Z_pos size T
  have norm : ∑ i, p i = 1 := by
    unfold p
    rw [← sum_div]
    exact (div_eq_iff zp.ne').mpr (by rw [one_mul, Z, dite_eq_left size])
  have purity : thermal L T = ∑ i, p i^2 := by
    unfold thermal p
    simp only [div_pow, ← sum_div]
    congr 1
    rw [Z, dite_eq_left size]
    apply sum_congr rfl
    intro i _
    rw [sq, ← exp_add]
    congr 1
    ring
  have order (i : State L) (v : ℝ) (hi : v ≤ m.E i) :
      p i ≤ exp (-T*(v + L*shiftK)) / Z L T := by
    apply div_le_div_of_nonneg_right _ zp.le
    apply exp_le_exp.mpr
    unfold shifted
    rw [← eng]
    exact mul_le_mul_of_nonpos_left (add_le_add_left hi _) (by linarith)
  have top (i : State L) : p i ≤ p m.g := by
    have h : m.E m.g ≤ m.E i := by
      by_cases eq : i = m.g
      · rw [eq]
      · exact (Physical.ground_unique m i eq).le
    have same : p m.g = exp (-T*(m.E m.g + L*shiftK)) / Z L T := by rw [eng]; rfl
    rw [same]
    exact order i _ h
  have attain (j : Fin 3) : f j ≠ m.g ∧ p (f j) = y := by
    refine ⟨(mult j).1, ?_⟩
    unfold p y shifted
    rw [← eng, (mult j).2]
  have ratio : exp (-(T*gap L)) * p m.g = y := by
    unfold p y shifted
    rw [← eng, sep, ← mul_div_assoc, ← exp_add]
    congr 2
    ring
  rw [purity]
  apply triplet_cap p m.g f inj (y := y) (fun _ => by unfold p; positivity) norm top
    (fun i hi => order i _ (other i hi)) attain hq
  simpa only [mul_assoc,ratio] using
    mul_le_mul_of_nonneg_right lo (show 0 ≤ p m.g by unfold p; positivity)

/-- Finite windows can now be certified using trace inequalities alone. -/
theorem finite_gap (sector : SectorData x gap) {L : ℕ} (size : 4 ≤ L)
    (even : L%2 = 0) {T : ℝ} (time : 0 < T)
    (high : Tail.P (3*exp (-(T/6200))) < thermal L T) :
    1/6200 < gap L := by
  by_contra! small
  have compare := mul_le_mul_of_nonneg_left small time.le
  exact high.not_ge (thermal_cap sector size even time (by positivity)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [compare])) (by norm_num)))

end
end SpinTwo.Chain
#print axioms SpinTwo.Chain.triplet_cap
#print axioms SpinTwo.Chain.thermal_cap
#print axioms SpinTwo.Chain.finite_gap
