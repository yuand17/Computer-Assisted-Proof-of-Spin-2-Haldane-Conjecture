import Haldane.Model.SpinOrder
import Haldane.Model.Field

/-!
The reflection estimate is on the full tensor-product space. Lifting
the block eigenvectors identifies its charge parameter with q − 2L.
-/
namespace Haldane.Model

theorem field_floor (L : ℕ) (hn : RingSize L) : FieldFloor L := by
  intro q e v hv he
  obtain ⟨w,hw,hH,hZ⟩ := lift_charge (by have := hn.1; omega) q e v hv he
  exact Field.energy_bound L hn e ((q.val : ℝ) - 2*L) w hw hH hZ

theorem physicalOrder_of_neutral
    (hn : ∀ L (hL : RingSize L), NeutralComparison L (by have := hL.1; omega)) :
    SpinTwo.PhysicalOrder 1 (levels model) :=
  physicalOrder_of_blocks field_floor hn

end Haldane.Model
