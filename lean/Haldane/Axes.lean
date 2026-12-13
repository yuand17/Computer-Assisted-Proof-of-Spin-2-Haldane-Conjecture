import Haldane.Law

/-! Normalized thermal and spatial weights at every admissible base point.
The length argument of `T` is the full physical ring length. In `S` it is
the half length, as in the scalar recurrence. -/
noncomputable section
namespace Haldane
open Real

structure Scaling (D : Data) where
  pos : ∀ {n t}, RingSize n → 0 < t → 0 < D.F n t
  time : ∀ (n : ℕ) (t : ℝ), RingSize n → 0 < t → Law
  space : ∀ (n : ℕ) (t : ℝ), RingSize n → 0 < t → Law
  ground : ∀ {n t} (hn : RingSize n) (ht : 0 < t),
    (time n t hn ht).x = exp (t * D.a n) / D.F n t
  excited : ∀ {n t} (hn : RingSize n) (ht : 0 < t) (i : ℕ),
    (time n t hn ht).b i ≤ exp (-t * D.gap n) * (time n t hn ht).x
  first : ∀ {n t} (hn : RingSize n) (ht : 0 < t),
    ∃ i, (time n t hn ht).b i = exp (-t * D.gap n) * (time n t hn ht).x
  scale_time : ∀ {n t j} (hn : RingSize n) (ht : 0 < t) (_ : 1 ≤ j),
    D.F n (j * t) = D.F n t ^ j * (time n t hn ht).moment j
  scale_space : ∀ {n L t j} (hn : RingSize n) (_hL : RingSize L) (ht : 0 < t)
    (_ : 1 ≤ j) (_ : (L : ℝ) = j * (n : ℝ)),
    D.F L t = D.F n t ^ j * (space n t hn ht).moment j

/-- The stronger input used for the finite preparation. -/
structure Axes (D : Data) extends Scaling D where
  floor : ∀ {n}, RingSize n → 2 / (n : ℝ) ≤ D.gap n

theorem RingSize.pos {n : ℕ} (hn : RingSize n) : 0 < (n : ℝ) := by
  have := hn.1
  exact_mod_cast (by omega : 0 < n)

theorem RingSize.twice {n : ℕ} (hn : RingSize n) : RingSize (2 * n) :=
  ⟨by have := hn.1; omega, even_two_mul n⟩

namespace Scaling
variable {D : Data} (H : Scaling D)
include H

theorem time_le {n : ℕ} {t j : ℝ} (hn : RingSize n) (ht : 0 < t) (hj : 1 ≤ j) :
    D.F n (j * t) ≤ D.F n t ^ j := by
  rw [H.scale_time hn ht hj]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (H.pos hn ht).le _)
    ((H.time n t hn ht).moment_le_one hj)

theorem space_le {n L : ℕ} {t j : ℝ} (hn : RingSize n) (hL : RingSize L)
    (ht : 0 < t) (hj : 1 ≤ j) (he : (L : ℝ) = j * (n : ℝ)) :
    D.F L t ≤ D.F n t ^ j := by
  rw [H.scale_space hn hL ht hj he]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (H.pos hn ht).le _)
    ((H.space n t hn ht).moment_le_one hj)

theorem time_two {n : ℕ} {t : ℝ} (hn : RingSize n) (ht : 0 < t) :
    (H.time n t hn ht).moment 2 = D.T n t := by
  unfold Data.T
  rw [H.scale_time hn ht (by norm_num : (1 : ℝ) ≤ 2), Real.rpow_two]
  have h := H.pos hn ht
  field_simp

theorem space_two {n : ℕ} {t : ℝ} (hn : RingSize n) (ht : 0 < t) :
    (H.space n (2 * t) hn (by positivity)).moment 2 = D.S n t := by
  unfold Data.S
  rw [H.scale_space hn hn.twice (by positivity : 0 < 2*t) (by norm_num : (1 : ℝ) ≤ 2)
    (by push_cast; ring), Real.rpow_two]
  have h := H.pos hn (by positivity : 0 < 2*t)
  field_simp

end Scaling
end Haldane
