import Haldane.Model.MinorPhysical
import Haldane.Model.StableKernel

/-! The neutral-sector comparison on every even spin-two ring. -/
namespace Haldane.Model.Minor

theorem neutral_unconditional {L : ℕ} (hL : 2 ≤ L) (he : Even L) :
    NeutralComparison L hL :=
  neutral_ordering hL he fun r _ => kernel_stable hL he r

/-- All interior charge sectors, including the neutral sector. -/
theorem all_sectors {L : ℕ} (hL : 2 ≤ L) (he : Even L)
    (lo q hi : Fin (4*L+1)) (hl : lo.val + 1 = q.val) (hh : q.val + 1 = hi.val)
    (j : Idx L q) (hj : j.val + 1 < Fintype.card (Sector L q)) :
    (blockBottom L lo + blockBottom L hi)/2 ≤
      (magneticBlock_isHermitian L q).eigenvalues₀ j := by
  refine sector_ordering hL he subSign ?_ (fun r _ => kernel_stable hL he r) lo q hi hl hh j hj
  intro σ hn
  have hs := subSign_sq σ
  simp [hn] at hs

end Haldane.Model.Minor
