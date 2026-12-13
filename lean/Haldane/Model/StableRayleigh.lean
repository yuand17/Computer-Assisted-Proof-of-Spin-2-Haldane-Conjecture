import Haldane.Model.StablePair
import Haldane.Model.StableFour
import Mathlib.Topology.Instances.Matrix

/-!
# Closed Rayleigh test for the complemented strand symbol

The two evaluations at 0 and 1 determine an affine slice. Testing a
strictly stable symbol at a possible zero in the upper half-plane gives
a closed inequality involving only those two evaluations. It survives
arbitrary limits defining the stable class, even if the slice disappears.
-/
noncomputable section
namespace Haldane.Stable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuous_symbol (x y : ι → ℂ × ℂ) :
    Continuous (fun D : Matrix (Finset ι) (Finset ι) ℂ => symbol D x y) := by
  unfold symbol
  fun_prop

private theorem mon_update_one (x : ι → ℂ × ℂ) (S : Finset ι) (j : ι) (v : ℂ) :
    mon (Function.update x j (1, v)) S =
      (if j ∈ S then v else 1) *
        ∏ i ∈ Finset.univ.erase j, (if i ∈ S then (x i).2 else (x i).1) := by
  unfold mon
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- A single output variable enters affinely when the other coordinate
of its homogeneous pair is set to one. -/
theorem symbol_slice_affine (D : Matrix (Finset ι) (Finset ι) ℂ)
    (x y : ι → ℂ × ℂ) (j : ι) (v : ℂ) :
    let f := fun z : ℂ => symbol D (Function.update x j (1, z)) y
    f v = f 0 + (f 1 - f 0) * v := by
  simp only [symbol, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  by_cases hj : j ∈ S <;> simp [mon_update_one, hj]
  ring

theorem stable_rayleigh {D : Matrix (Finset ι) (Finset ι) ℂ} (hd : IsStable D)
    (x y : ι → ℂ × ℂ) (hx : ∀ i, ClosedPair (x i)) (hy : ∀ i, ClosedPair (y i)) (j : ι) :
    let f := fun v : ℂ => symbol D (Function.update x j (1, v)) y
    0 ≤ (f 0).im * (f 1 - f 0).re - (f 0).re * (f 1 - f 0).im := by
  let f (v : ℂ) (M : Matrix (Finset ι) (Finset ι) ℂ) :=
    symbol M (Function.update x j (1, v)) y
  let g := fun M => f 1 M - f 0 M
  have hf (v : ℂ) : Continuous (f v) := continuous_symbol _ _
  have hg : Continuous g := (hf 1).sub (hf 0)
  have hc : IsClosed {M | 0 ≤ (f 0 M).im * (g M).re - (f 0 M).re * (g M).im} :=
    isClosed_le continuous_const <|
      ((Complex.continuous_im.comp (hf 0)).mul (Complex.continuous_re.comp hg)).sub
      ((Complex.continuous_re.comp (hf 0)).mul (Complex.continuous_im.comp hg))
  refine closure_minimal ?_ hc hd
  intro M hM
  change 0 ≤ (f 0 M).im * (g M).re - (f 0 M).re * (g M).im
  apply affine_rayleigh
  intro v hv
  rw [show f 0 M + g M * v = f v M from (symbol_slice_affine M x y j v).symm]
  refine (show Strict M from hM) _ y ?_ hy
  intro i
  by_cases hij : i = j
  · subst i
    rw [Function.update_self]
    exact ClosedPair.one hv.le
  · rw [Function.update_of_ne hij]
    exact hx i

end Haldane.Stable
