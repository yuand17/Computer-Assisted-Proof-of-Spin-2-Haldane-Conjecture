import Haldane.Model.StableSlice
import Haldane.Model.StableRayleigh

/-! The adjacent-set determinant sign from a stable matrix symbol. -/
namespace Haldane.Stable
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_nonpos {D : Matrix (Finset ι) (Finset ι) ℂ} (hd : IsStable D)
    (hc : ∀ s t, s.card ≠ t.card → D s t = 0)
    (hm : ∀ s t, D s t = D t s) (hr : ∀ s t, (D s t).im = 0)
    {I : Finset ι} {i j : ι} (hi : i ∉ I) (hj : j ∉ I) (hij : i ≠ j) :
    let S := insert i I
    let T := insert j I
    let U := insert i T
    let a := (D I I).re * (D U U).re
    let b := (D S S).re * (D T T).re
    let e := (D S T).re^2
    (a-b-e)^2-4*b*e ≤ 0 := by
  let S := insert i I
  let T := insert j I
  let U := insert i T
  apply four_det_of_rayleigh (U := (D U U).re) (D := (D I I).re)
    (S := (D S S).re) (T := (D T T).re) (c := (D S T).re)
  intro u v
  have h := stable_rayleigh hd (sliceOut I i j Complex.I 0) (sliceIn I i j u v)
    (sliceOut_closed _ _ _ (by simp) (by simp)) (sliceIn_closed _ _ _ (by simp) (by simp)) j
  have eq (z : ℂ) : Function.update (sliceOut I i j Complex.I 0) j (1,z) =
      sliceOut I i j Complex.I z := by
    funext k
    by_cases he : k = j
    · subst k
      simp [sliceOut, hij.symm]
    · rw [Function.update_of_ne he]
      simp [sliceOut, he]
  have real (s t : Finset ι) : ((D s t).re : ℂ) = D s t :=
    Complex.ext rfl (hr s t).symm
  simp only [eq, slice_symbol hc hm hi hj hij] at h
  simp only [four, real, S, T, U]
  exact h

end Haldane.Stable
