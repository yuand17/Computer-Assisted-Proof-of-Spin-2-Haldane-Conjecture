import Haldane.Basic

/-!
An exchange changes one occupied and one unoccupied site. Any function
which is constant on these edges is constant on the entire sector.
Applying this to a ratio singles out a non-vanishing two-row minor.
-/

namespace Haldane.Model.Minor
open Finset
variable {ι : Type} [DecidableEq ι] {k : ℕ}

/-- The exchange graph is connected. Move an element of the symmetric
difference at each step, keeping the sector size fixed. -/
theorem eq_of_exchange {α : Type*} (f : Finset ι → α)
    (edge : ∀ s t : Finset ι, s.card = k → t.card = k →
      (s \ t).card = 1 → (t \ s).card = 1 → f s = f t)
    (s t : Finset ι) (hs : s.card = k) (ht : t.card = k) : f s = f t := by
  by_cases h : s = t
  · rw [h]
  have hst : ¬ s ⊆ t := fun e ↦ h (eq_of_subset_of_card_le e (by omega))
  have hts : ¬ t ⊆ s := fun e ↦ h (eq_of_subset_of_card_le e (by omega)).symm
  obtain ⟨a, ha, hat⟩ := not_subset.mp hst
  obtain ⟨b, hb, hbs⟩ := not_subset.mp hts
  let u := insert b (s.erase a)
  have hu : u.card = k := by
    have hbe : b ∉ s.erase a := fun h ↦ hbs (mem_of_mem_erase h)
    exact (card_insert_of_notMem hbe).trans ((card_erase_add_one ha).trans hs)
  have hsu : (s \ u).card = 1 := by
    refine card_eq_one.mpr ⟨a, ?_⟩
    ext j
    simp only [u, mem_sdiff, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨hj, hnot⟩
      exact of_not_not (fun hne ↦ hnot (.inr ⟨hne, hj⟩))
    · rintro rfl
      refine ⟨ha, ?_⟩
      rintro (rfl | he)
      · exact hbs ha
      · exact he.1 rfl
  have hus : (u \ s).card = 1 := by
    rw [card_sdiff_eq_card_sdiff_iff.mpr (hu.trans hs.symm), hsu]
  have hlt : (u \ t).card < (s \ t).card := by
    have he : u \ t = (s \ t).erase a := by
      ext j
      simp only [u, mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hne, hj⟩, hnot⟩
        · exact (hnot hb).elim
        · exact ⟨hne, hj, hnot⟩
      · rintro ⟨hne, hj, hnot⟩
        exact ⟨.inr ⟨hne, hj⟩, hnot⟩
    rw [he]
    exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨ha, hat⟩)
  exact (edge s u hs hu hsu hus).trans (eq_of_exchange f edge u t hu ht)
termination_by (s \ t).card

/-- A nowhere-zero first column and a nonproportional second column have
a nonzero determinant on a pair related by a single exchange. -/
theorem exists_exchange (x y : Finset ι → ℝ)
    (hx : ∀ s, s.card = k → x s ≠ 0)
    (h : ¬ ∃ a : ℝ, ∀ s, s.card = k → y s = a * x s) :
    ∃ s t : Finset ι, s.card = k ∧ t.card = k ∧ (s \ t).card = 1 ∧
      (t \ s).card = 1 ∧ x s * y t - y s * x t ≠ 0 := by
  by_contra hnone
  apply h
  by_cases hem : ∃ s : Finset ι, s.card = k
  · obtain ⟨s, hs⟩ := hem
    refine ⟨y s / x s, fun t ht ↦ ?_⟩
    have he : y s / x s = y t / x t := by
      refine eq_of_exchange (fun u ↦ y u / x u) ?_ s t hs ht
      intro u v hu hv huv hvu
      have hz : x u * y v - y u * x v = 0 := by
        by_contra hne
        exact hnone ⟨u, v, hu, hv, huv, hvu, hne⟩
      exact (div_eq_div_iff (hx u hu) (hx v hv)).mpr (by linarith)
    rw [he, div_mul_cancel₀ _ (hx t ht)]
  · exact ⟨0, fun t ht ↦ (hem ⟨t, ht⟩).elim⟩

omit [DecidableEq ι] in
/-- The embedding into the strand sector need only be injective.
It need not preserve the orthogonality of the input eigenvectors. -/
theorem nonproportional_of_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x y : V} (W : V →ₗ[ℝ] ({s : Finset ι // s.card = k} → ℝ))
    (hinj : Function.Injective W) (hxy : LinearIndependent ℝ ![x,y]) :
    ¬ ∃ a : ℝ, ∀ s, (W y) s = a * (W x) s := by
  rintro ⟨a, h⟩
  have hy : y = a • x := by
    apply hinj
    rw [map_smul]
    exact funext h
  have hzero : (-a) • x + (1 : ℝ) • y = 0 := by rw [hy, one_smul, neg_smul, neg_add_cancel]
  exact one_ne_zero ((LinearIndependent.pair_iff.mp hxy) _ _ hzero).2

/-- Version with explicit coordinates on all subsets and the linear
embedding restricted to the sector of interest. -/
theorem exists_exchange_of_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (W : V →ₗ[ℝ] (Finset ι → ℝ))
    (hinj : Function.Injective (fun v : V ↦ fun s : {s : Finset ι // s.card = k} ↦ W v s))
    (hxy : LinearIndependent ℝ ![x,y]) (hx : ∀ s, s.card = k → W x s ≠ 0) :
    ∃ s t : Finset ι, s.card = k ∧ t.card = k ∧ (s \ t).card = 1 ∧
      (t \ s).card = 1 ∧ W x s * W y t - W y s * W x t ≠ 0 := by
  let A : V →ₗ[ℝ] ({s : Finset ι // s.card = k} → ℝ) :=
    { toFun := fun v s ↦ W v s
      map_add' := by intro a b; funext s; simp
      map_smul' := by intro a b; funext s; simp }
  apply exists_exchange _ _ hx
  rintro ⟨a, ha⟩
  exact nonproportional_of_injective A hinj hxy ⟨a, fun s ↦ ha _ s.property⟩

end Haldane.Model.Minor
