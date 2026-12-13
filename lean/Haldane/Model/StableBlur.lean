import Haldane.Model.StablePair
import Mathlib.Topology.Instances.Matrix

/-!
# Passing from interior nonvanishing to the closed class of stable symbols

In homogeneous coordinates an arbitrarily small complex-linear perturbation
maps every nonzero closed upper-half-plane input strictly into the interior.
Expanding the resulting products gives a perturbation of the coefficient
matrix. This makes the closure argument work even for a limiting zero symbol.
-/
noncomputable section
namespace Haldane.Stable
open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def change (ε : ℝ) (S T : Finset ι) : ℂ :=
  (∏ i ∈ T, if i ∈ S then (1 : ℂ) else -Complex.I * ε) *
    ∏ i ∈ Tᶜ, if i ∈ S then Complex.I * ε else 1

private theorem mon_split (x : ι → ℂ × ℂ) (T : Finset ι) :
    mon x T = (∏ i ∈ T, (x i).2) * ∏ i ∈ Tᶜ, (x i).1 := by
  unfold mon
  rw [← Finset.prod_mul_prod_compl T]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => ite_eq_left hi
  · exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.mp hi)

private theorem mon_smooth (ε : ℝ) (x : ι → ℂ × ℂ) (S : Finset ι) :
    mon (fun i => smooth ε (x i)) S = ∑ T, change ε S T * mon x T := by
  let f := fun i => (if i ∈ S then (1 : ℂ) else -Complex.I * ε) * (x i).2
  let g := fun i => (if i ∈ S then Complex.I * ε else 1) * (x i).1
  calc
    _ = ∏ i, (f i + g i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [f, g, smooth, hi]
      ring
    _ = _ := by
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [mon_split]
      simp only [change, f, g, Finset.prod_mul_distrib]
      ring

private theorem change_zero (S T : Finset ι) :
    change 0 S T = if T = S then 1 else 0 := by
  split
  · subst T
    unfold change
    rw [Finset.prod_eq_one (fun i hi => ite_eq_left hi),
      Finset.prod_eq_one (fun i hi => ite_eq_right (Finset.mem_compl.mp hi)), one_mul]
  · next h =>
    unfold change
    by_contra hne
    apply h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    ext i
    constructor
    · intro hi
      by_contra hsi
      exact Finset.prod_ne_zero_iff.mp h₁ i hi (by simp [hsi])
    · intro hi
      by_contra hti
      exact Finset.prod_ne_zero_iff.mp h₂ i (Finset.mem_compl.mpr hti) (by simp [hi])

private theorem change_continuous (S T : Finset ι) :
    Continuous (fun ε : ℝ => change ε S T) := by
  unfold change
  apply Continuous.mul
  · apply continuous_finsetProd
    intro i hi
    by_cases h : i ∈ S <;> simp only [h, ↓reduceIte] <;> fun_prop
  · apply continuous_finsetProd
    intro i hi
    by_cases h : i ∈ S <;> simp only [h, ↓reduceIte] <;> fun_prop

variable (D : Matrix (Finset ι) (Finset ι) ℂ)

private def blur (ε : ℝ) : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.of fun S T => ∑ A, ∑ B, D A B * change ε A S * change ε Bᶜ Tᶜ

private theorem blur_zero : blur D 0 = D := by
  ext S T
  simp [blur, change_zero, compl_inj_iff]

private theorem blur_continuous : Continuous (blur D) := by
  refine continuous_matrix fun S T => ?_
  simp only [blur, Matrix.of_apply]
  refine continuous_finsetSum _ fun A _ => continuous_finsetSum _ fun B _ => ?_
  exact (continuous_const.mul (change_continuous A S)).mul (change_continuous Bᶜ Tᶜ)

private theorem mon_smooth_compl (ε : ℝ) (y : ι → ℂ × ℂ) (B : Finset ι) :
    mon (fun i => smooth ε (y i)) Bᶜ = ∑ T, change ε Bᶜ Tᶜ * mon y Tᶜ := by
  let e : Finset ι ≃ Finset ι := ⟨compl, compl, compl_compl, compl_compl⟩
  rw [mon_smooth]
  exact (e.sum_comp (fun T => change ε Bᶜ T * mon y T)).symm

private theorem symbol_blur (ε : ℝ) (x y : ι → ℂ × ℂ) :
    symbol (blur D ε) x y = symbol D (fun i => smooth ε (x i)) (fun i => smooth ε (y i)) := by
  unfold symbol
  simp only [blur, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [mon_smooth, mon_smooth_compl, Finset.mul_sum _ _ (D A B), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine Finset.sum_congr rfl fun T _ => ?_
  ring

/-- Strict nonvanishing on open inputs suffices. Varying the argument in
each homogeneous slot gives a convergent family of strictly stable matrices. -/
theorem stable_of_interior
    (hD : ∀ x y, (∀ i, Interior (x i)) → (∀ i, Interior (y i)) → symbol D x y ≠ 0) :
    IsStable D := by
  have hlim : Tendsto (blur D) (𝓝[>] 0) (𝓝 D) := by
    simpa only [blur_zero] using
      ((blur_continuous D).continuousAt.tendsto (x := 0)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  intro x y hx hy
  rw [symbol_blur]
  exact hD _ _ (fun i => smooth_interior hε (hx i)) (fun i => smooth_interior hε (hy i))

end Haldane.Stable
