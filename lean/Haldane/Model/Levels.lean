import CertifiedGaps.Ring.Gap
import Haldane.SpinTwo

/-!
# Energy levels of the periodic five-state Hamiltonian

The finite-dimensional spectral theorem lists eigenvalues in decreasing
order. Reversing that list gives the lowest and second-lowest levels with
multiplicity. A single bijection carries all thermal sums and the gap
statement from the configuration-indexed spectrum to this ordered list.
-/
noncomputable section
namespace Haldane.Model

open CertifiedGaps

theorem card_config (n : ℕ) : Fintype.card (Fin n → Fin 5) = 5^n := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The eigenvalue index in the configuration space for an increasing rank. -/
def levelIndex (n : ℕ) : Fin (5^n) ≃ (Fin n → Fin 5) :=
  ((finCongr (card_config n).symm).trans Fin.revPerm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))

variable (R : RPRing (Fin 5) (Fin 3))

/-- Only indices below the Hilbert dimension are energy levels.
The zero extension makes the interface with the scalar recursion total. -/
def levels : SpinTwo.Levels := fun n i ↦
  if hi : i < 5^n then R.spectrum n (levelIndex n ⟨i,hi⟩) else 0

theorem levels_eq {n i : ℕ} (hi : i < 5^n) :
    levels R n i = R.spectrum n (levelIndex n ⟨i,hi⟩) :=
  dite_eq_left hi

theorem levels_index (n : ℕ) (i : Fin (5^n)) :
    levels R n i.val = R.spectrum n (levelIndex n i) :=
  levels_eq R i.isLt

theorem levels_reverse (n : ℕ) (i : Fin (5^n)) :
    levels R n i.val = (R.hamiltonian_isHermitian n).eigenvalues₀
      (i.cast (card_config n).symm).rev := by
  rw [levels_index, RPRing.spectrum, Matrix.IsHermitian.eigenvalues]
  simp only [levelIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem levels_mono {n i j : ℕ} (hij : i ≤ j) (hj : j < 5^n) :
    levels R n i ≤ levels R n j := by
  let a : Fin (5^n) := ⟨i, hij.trans_lt hj⟩
  let b : Fin (5^n) := ⟨j, hj⟩
  rw [show levels R n i = _ from levels_reverse R n a,
    show levels R n j = _ from levels_reverse R n b]
  apply (R.hamiltonian_isHermitian n).eigenvalues₀_antitone
  exact Fin.rev_le_rev.mpr ((Fin.cast_le_cast _).mpr hij)

theorem levels_leastExcited {n i : ℕ} (_hn : RingSize n) (hi : 1 ≤ i) (hd : i < 5^n) :
    levels R n 1 ≤ levels R n i := levels_mono R hi hd

theorem ground_le (n : ℕ) (i : Fin n → Fin 5) :
    levels R n 0 ≤ R.spectrum n i := by
  obtain ⟨j,rfl⟩ := (levelIndex n).surjective i
  rw [← levels_index]
  exact levels_mono R (Nat.zero_le _) j.isLt

theorem ground_attained (n : ℕ) : ∃ i, R.spectrum n i = levels R n 0 :=
  ⟨_, (levels_eq R (n := n) (i := 0) (by positivity)).symm⟩

/-- Counting entries at a chosen energy gives the actual dimension of
the corresponding eigenspace of the Hamiltonian. -/
theorem levels_count (n : ℕ) (e : ℝ) :
    (Finset.univ.filter (fun i : Fin (5^n) ↦ levels R n i.val = e)).card =
      Module.finrank ℂ (Module.End.eigenspace (R.hamiltonian n).toEuclideanLin (e : ℂ)) := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (R.hamiltonian_isHermitian n)
  rw [← hs.card_filter_eigenvalues_eq finrank_euclideanSpace]
  refine Finset.card_equiv ((finCongr (card_config n).symm).trans Fin.revPerm) fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, levels_reverse]
  exact Complex.ofReal_inj.symm

/-- A simple ground and a first-excited eigenspace of dimension at least
three force the first three entries above the ground to agree. -/
theorem triplet_levels {n : ℕ} (hn : RingSize n)
    (hgap : levels R n 0 < levels R n 1)
    (h : 3 ≤ Module.finrank ℂ (Module.End.eigenspace (R.hamiltonian n).toEuclideanLin
        (levels R n 1 : ℂ))) :
    levels R n 2 = levels R n 1 ∧ levels R n 3 = levels R n 1 := by
  have hd : 3 < 5^n := by
    have : (5:ℕ)^4 ≤ 5^n := Nat.pow_le_pow_right (by decide) hn.1
    omega
  rw [← levels_count] at h
  have h3 : levels R n 3 ≤ levels R n 1 := by
    by_contra! hlt
    let a : Fin (5^n) := ⟨1, by omega⟩
    let b : Fin (5^n) := ⟨2, by omega⟩
    have hsub : Finset.univ.filter (fun i : Fin (5^n) ↦ levels R n i.val = levels R n 1)
        ⊆ ({a, b} : Finset (Fin (5^n))) := by
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      have h0 : i.val ≠ 0 := fun e => hgap.ne (e ▸ he)
      have hi3 : i.val < 3 := by
        by_contra! hg
        exact hlt.not_ge ((levels_mono R hg i.isLt).trans_eq he)
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : i.val = 1 ∨ i.val = 2) with e | e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    exact (by decide : ¬ (3:ℕ) ≤ 2) (h.trans ((Finset.card_le_card hsub).trans Finset.card_le_two))
  have h12 := levels_mono R (by decide : 1 ≤ 2) (by omega : 2 < 5^n)
  have h23 := levels_mono R (by decide : 2 ≤ 3) hd
  exact ⟨(h23.trans h3).antisymm h12, h3.antisymm (h12.trans h23)⟩

/-- This is an equality of sums with multiplicity, not just an equality
of the sets of possible energies. -/
theorem sum_levels {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℝ → M) :
    ∑ i ∈ Finset.range (5^n), f (levels R n i) = ∑ i, f (R.spectrum n i) := by
  rw [Finset.sum_range, ← (levelIndex n).sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg f (levels_index R n i)

theorem partition_eq_levels (n : ℕ) (t : ℝ) :
    R.partitionFunction n t =
      ∑ i ∈ Finset.range (5^n), Real.exp (-(t * levels R n i)) := by
  rw [R.partitionFunction_eq_sum]
  exact (sum_levels R n (fun e ↦ Real.exp (-(t * e)))).symm

theorem shiftedTrace_eq (n : ℕ) (t : ℝ) :
    SpinTwo.shiftedTrace 1 (levels R) n t =
      Real.exp (-t * (n * SpinTwo.K)) * R.partitionFunction n t := by
  rw [SpinTwo.shiftedTrace, partition_eq_levels, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_add, div_one]
  congr 1
  ring

/-- The extensive shift cancels in the two purity ratios. -/
theorem thermalPurity_shifted (n : ℕ) (t : ℝ) :
    R.thermalPurity n t =
      SpinTwo.shiftedTrace 1 (levels R) n (2*t) / SpinTwo.shiftedTrace 1 (levels R) n t ^ 2 := by
  rw [RPRing.thermalPurity, shiftedTrace_eq, shiftedTrace_eq, mul_pow,
    show -(2*t) * ((n:ℝ) * SpinTwo.K) = (↑(2:ℕ):ℝ) * (-t * (n * SpinTwo.K)) by ring,
    Real.exp_nat_mul, mul_div_mul_left _ _ (pow_ne_zero _ (Real.exp_pos _).ne')]

theorem spatialPurity_shifted (n : ℕ) (t : ℝ) :
    R.spatialPurity n t =
      SpinTwo.shiftedTrace 1 (levels R) (2*n) t / SpinTwo.shiftedTrace 1 (levels R) n t ^ 2 := by
  rw [RPRing.spatialPurity, shiftedTrace_eq, shiftedTrace_eq, mul_pow,
    show -t * ((↑(2*n : ℕ):ℝ) * SpinTwo.K) =
      (↑(2:ℕ):ℝ) * (-t * (n * SpinTwo.K)) by push_cast; ring,
    Real.exp_nat_mul, mul_div_mul_left _ _ (pow_ne_zero _ (Real.exp_pos _).ne')]

/-- The strict configuration-space comparison is exactly the strict
inequality on the first two ordered levels. No uniqueness or simplicity
is needed as an extra premise. -/
theorem gapGT_iff {n : ℕ} (hn : 0 < n) {c : ℝ} :
    GapGT (R.spectrum n) c ↔ c < levels R n 1 - levels R n 0 := by
  have hd : 1 < 5^n := by
    have : 5^1 ≤ (5 : ℕ)^n := Nat.pow_le_pow_right (by decide) hn
    omega
  let i₀ : Fin (5^n) := ⟨0, by omega⟩
  let i₁ : Fin (5^n) := ⟨1, hd⟩
  have h₀ : R.spectrum n (levelIndex n i₀) = levels R n 0 :=
    (levels_index R n i₀).symm
  have h₁ : R.spectrum n (levelIndex n i₁) = levels R n 1 :=
    (levels_index R n i₁).symm
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : j = levelIndex n i₀
    · subst j
      have hne : levelIndex n i₁ ≠ levelIndex n i₀ :=
        (levelIndex n).injective.ne (by simp [i₁,i₀])
      have ht := hj _ hne
      rw [h₀,h₁] at ht
      linarith
    · have ht := hj _ (Ne.symm h)
      rw [h₀] at ht
      linarith only [ht, ground_le R n j, levels_mono R (Nat.zero_le _) hd]
  · intro h
    refine ⟨levelIndex n i₀, ?_⟩
    intro j hne
    obtain ⟨i,rfl⟩ := (levelIndex n).surjective j
    have hi : 1 ≤ i.val := by
      by_contra! hlt
      exact hne (congrArg (levelIndex n) (Fin.ext (show i.val = 0 by omega)))
    rw [h₀, ← levels_index]
    linarith only [h, levels_mono R hi i.isLt]

/-- A thermal test on a single ring. The estimate concerns the second
eigenvalue with multiplicity and requires no spin-sector ordering input. -/
theorem gap_of_thermal_test {n : ℕ} (hn : 0 < n) {B p c : ℝ} (hB : 0 < B)
    (hp : 0 < p) (hT : p ≤ R.thermalPurity n B)
    (hc : Real.exp (B*c) * (1-p) < p) :
    c < levels R n 1 - levels R n 0 := by
  apply (gapGT_iff R hn).mp
  apply CertifiedGaps.gapGT_of_thermalPurity (ι := fun L ↦ Fin L → Fin 5)
    R.spectrum n hB (z := 1-p) (by linarith)
  · rw [sub_sub_cancel]
    simpa only [RPRing.thermalPurity, R.partitionFunction_eq_sum,
      CertifiedGaps.thermalPurity, CertifiedGaps.partitionFunction] using hT
  · rwa [sub_sub_cancel]

theorem thermal_gap {n : ℕ} (hn : 0 < n) {B p : ℝ} (hB : 0 < B)
    (hp : 0 < p) (hT : p ≤ R.thermalPurity n B)
    (hc : Real.exp (B * (1/6200)) * (1-p) < p) :
    1/6200 < levels R n 1 - levels R n 0 :=
  gap_of_thermal_test R hn hB hp hT hc

/-- A finite option for checking the entire prefix using thermal traces. -/
def PrefixTests (N : ℕ) : Prop :=
  ∀ n : ℕ, RingSize n → n < N → 3/4 ≤ R.thermalPurity n 6200

private theorem prefix_margin {N : ℕ} (P : PrefixTests R N) {n : ℕ}
    (hn : RingSize n) (hlt : n < N) :
    (1 + Real.log 3) / 12400 < levels R n 1 - levels R n 0 := by
  refine gap_of_thermal_test R (by have := hn.1; omega) (by norm_num)
    (by norm_num) (P n hn hlt) ?_
  have hl : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have he : Real.exp (6200 * ((1 + Real.log 3)/12400)) < 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mp (by linarith)
  linarith

private theorem prefix_constant : (1:ℝ)/6200 < (1 + Real.log 3) / 12400 := by
  have hl : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  linarith

theorem prefix_gap {N : ℕ} (P : PrefixTests R N) {n : ℕ}
    (hn : RingSize n) (hlt : n < N) : 1/6200 < levels R n 1 - levels R n 0 :=
  prefix_constant.trans (prefix_margin R P hn hlt)

/-- A strict margin common to all lengths survives taking the infimum. -/
theorem inf_of_margin {b : ℝ} (hb : 1/6200 < b)
    (h : ∀ n : ℕ, RingSize n → b ≤ levels R n 1 - levels R n 0) :
    1/6200 < sInf ((fun n => levels R n 1 - levels R n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}) := by
  refine hb.trans_le (le_csInf ⟨_, 4, ?_, rfl⟩ ?_)
  · norm_num [Nat.even_iff]
  · rintro _ ⟨n, hn, rfl⟩
    exact h n hn

/-- Combine a finite collection of thermal tests and a uniform tail
estimate, even when the first level of each ring is not classified by spin. -/
theorem inf_of_prefix {N : ℕ} (P : PrefixTests R N) {b : ℝ} (hb : 1/6200 < b)
    (h : ∀ n : ℕ, RingSize n → N ≤ n → b ≤ levels R n 1 - levels R n 0) :
    1/6200 < sInf ((fun n => levels R n 1 - levels R n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}) := by
  refine inf_of_margin R (lt_min prefix_constant hb) ?_
  intro n hn
  rcases lt_or_ge n N with hlt | hge
  · exact (min_le_left _ _).trans (prefix_margin R P hn hlt).le
  · exact (min_le_right _ _).trans (h n hn hge)

/-! ### Restoring the exchange constant in the Hamiltonian -/

open Unitary Matrix Polynomial

private theorem charpoly_scale {ι : Type*} [DecidableEq ι] [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (J : ℝ) :
    ((J : ℂ) • A).charpoly.roots =
      A.charpoly.roots.map (fun z ↦ (J:ℂ)*z) := by
  have hs : ((J:ℂ) • A).charpoly = ∏ i, (X - Polynomial.C ((J:ℂ) * (hA.eigenvalues i : ℂ))) := by
    conv_lhs =>
      rw [hA.spectral_theorem, ← map_smul, conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc]
    have hd : (J:ℂ) • diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        diagonal (fun i ↦ (J:ℂ)*(hA.eigenvalues i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [hij]
    rw [hd]; simp [charpoly_diagonal]
  rw [hs, hA.roots_charpoly_eq_eigenvalues, Polynomial.roots_prod]
  · simp [-map_mul]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

private theorem eigenvalues_scale {ι : Type*} [DecidableEq ι] [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {J : ℝ} (hJ : 0 < J)
    (h : ((J:ℂ) • A).IsHermitian) :
    h.eigenvalues₀ = fun i ↦ J * hA.eigenvalues₀ i := by
  rw [← List.ofFn_inj, ← h.sort_roots_charpoly_eq_eigenvalues₀, charpoly_scale hA J,
    hA.roots_charpoly_eq_eigenvalues₀, Fin.univ_val_map, Multiset.map_coe, Multiset.map_coe,
    List.map_ofFn, List.map_ofFn, Multiset.coe_sort]
  have hf : (RCLike.re ∘ ((fun z : ℂ ↦ (J:ℂ) * z) ∘
      (RCLike.ofReal ∘ hA.eigenvalues₀))) = fun i ↦ J * hA.eigenvalues₀ i := by
    ext i
    simp
  rw [hf]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact Antitone.sortedGE_ofFn (fun _ _ hij =>
    mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hJ.le)

/-- The exact Hamiltonian at physical coupling J. -/
def coupledHamiltonian (J : ℝ) (n : ℕ) :
    Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ :=
  (J : ℂ) • R.hamiltonian n

theorem coupled_isHermitian (J : ℝ) (n : ℕ) :
    (coupledHamiltonian R J n).IsHermitian :=
  (R.hamiltonian_isHermitian n).smul (by simp [IsSelfAdjoint])

/-- Physical energies read directly from the ordered spectral theorem for
the rescaled Hamiltonian. As for `levels`, indices above the last energy
are set to zero. -/
def physicalLevels (J : ℝ) : SpinTwo.Levels := fun n i ↦
  if hi : i < 5^n then (coupled_isHermitian R J n).eigenvalues₀
    ((⟨i,hi⟩ : Fin (5^n)).cast (card_config n).symm).rev else 0

theorem physicalLevels_eq {J : ℝ} (hJ : 0 < J) (n i : ℕ) :
    physicalLevels R J n i = J * levels R n i := by
  unfold physicalLevels
  split
  · rename_i hi
    refine (congrFun (eigenvalues_scale (R.hamiltonian_isHermitian n) hJ
      (coupled_isHermitian R J n)) ((⟨i,hi⟩ : Fin (5^n)).cast (card_config n).symm).rev).trans ?_
    exact congrArg (J * ·) (levels_reverse R n ⟨i,hi⟩).symm
  · rename_i hi
    simp [levels, hi]

theorem shiftedTrace_physicalLevels {J : ℝ} (hJ : 0 < J) (n : ℕ) (t : ℝ) :
    SpinTwo.shiftedTrace J (physicalLevels R J) n t = SpinTwo.shiftedTrace 1 (levels R) n t := by
  simp only [SpinTwo.shiftedTrace, physicalLevels_eq R hJ, mul_div_cancel_left₀ _ hJ.ne', div_one]

/-- A uniform bound for the dimensionless spectrum in physical units.
The use of the infimum, rather than separate strict bounds, preserves
a margin uniform in the length. -/
theorem physical_gap_inf {J : ℝ} (hJ : 0 < J)
    (h : 1/6200 < sInf ((fun n => levels R n 1 - levels R n 0) '' {n : ℕ | 4 ≤ n ∧ Even n})) :
    J/6200 < sInf ((fun n => physicalLevels R J n 1 - physicalLevels R J n 0) ''
      {n : ℕ | 4 ≤ n ∧ Even n}) := by
  let gaps := (fun n => levels R n 1 - levels R n 0) '' {n : ℕ | 4 ≤ n ∧ Even n}
  have hb : BddBelow gaps := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, ⟨hn,_⟩, rfl⟩
    have hdim : 5^4 ≤ (5:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
    exact sub_nonneg.mpr (levels_mono R (Nat.zero_le _) (by omega))
  have hscale : J/6200 < J*sInf gaps := by
    simpa only [mul_div_assoc', mul_one] using mul_lt_mul_of_pos_left h hJ
  refine hscale.trans_le (le_csInf ⟨_, 4, ?_, rfl⟩ ?_)
  · norm_num [Nat.even_iff]
  · rintro _ ⟨n,hn,rfl⟩
    change J * sInf gaps ≤ physicalLevels R J n 1 - physicalLevels R J n 0
    rw [physicalLevels_eq R hJ, physicalLevels_eq R hJ, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (csInf_le hb ⟨n,hn,rfl⟩) hJ.le

end Haldane.Model
