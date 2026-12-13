import Haldane.Model.StableTensor
import Haldane.Model.StableShuffle

/-!
# The projector onto symmetric strands on every site

The fiber normalization of the physical embedding gives exactly the
tensor product of the four-strand shuffles.
-/
namespace Haldane.Stable
open Haldane.Model.Minor

theorem projector_eq_tensor (L : ℕ) :
    symmProjection L = siteTensor L project4 := by
  ext s t
  rw [symmProjection_prod]
  rfl

theorem stable_projector_of_local (L : ℕ) (h : IsStable project4) :
    IsStable (symmProjection L) := by
  rw [projector_eq_tensor]
  exact stable_siteTensor L h

/-- The physical range projection is stable for every number of sites. -/
theorem stable_projector (L : ℕ) : IsStable (symmProjection L) :=
  stable_projector_of_local L project4_stable

end Haldane.Stable
