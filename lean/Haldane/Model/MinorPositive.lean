import Haldane.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Absolute values for a nonsymmetric positive transfer

An entrywise nonnegative matrix C does not have to be self-adjoint.
The energy comparison is made using a positive definite matrix B, in
which the shifted form l B − B C is positive semidefinite.
-/
namespace Haldane.Model.Minor
open Matrix
open scoped ComplexOrder
variable {α : Type} [Fintype α] {B C : Matrix α α ℝ} {l : ℝ}

/-- At the spectral bound the triangle inequality on each row becomes
an equality. The weight B is nonnegative entrywise as well as positive
definite. No positivity of its square root is required entrywise. -/
theorem weighted_abs (hB : B.PosDef) (hb : ∀ i j, 0 ≤ B i j)
    (hc : ∀ i j, 0 ≤ C i j) (hd : (l • B - B * C).PosSemidef)
    (v : α → ℝ) (he : C *ᵥ v = l • v) :
    C *ᵥ (fun i => |v i|) = l • (fun i => |v i|) := by
  let z : α → ℝ := fun i => |v i|
  have hrow (i : α) : (l • z) i ≤ (C *ᵥ z) i := by
    calc
      (l • z) i = l * |v i| := rfl
      _ ≤ |l| * |v i| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ = |(C *ᵥ v) i| := by rw [he, Pi.smul_apply, smul_eq_mul, abs_mul]
      _ ≤ ∑ j, |C i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = (C *ᵥ z) i := by
        exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hc i j)]
  have hle (i : α) : ((l • B - B * C) *ᵥ z) i ≤ 0 := by
    rw [sub_mulVec, smul_mulVec, ← mulVec_smul, ← mulVec_mulVec, Pi.sub_apply, sub_nonpos]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hb i j)
  have heq : star z ⬝ᵥ ((l • B - B * C) *ᵥ z) = 0 := by
    apply le_antisymm _ (hd.dotProduct_mulVec_nonneg z)
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (by simp [z]) (hle i)
  have hz := hd.dotProduct_mulVec_zero_iff.mp heq
  rw [sub_mulVec, smul_mulVec, ← mulVec_smul, ← mulVec_mulVec, sub_eq_zero] at hz
  exact hB.mulVec_injective hz.symm

/-- Strict positivity propagates along directed positive matrix entries. -/
theorem propagate_support (hc : ∀ i j, 0 ≤ C i j)
    (hconn : ∀ P : α → Prop, (∀ i j, C i j ≠ 0 → P j → P i) → (∃ i, P i) → ∀ i, P i)
    (z : α → ℝ) (hz : ∀ i, 0 ≤ z i) (hp : ∃ i, 0 < z i)
    (he : C *ᵥ z = l • z) : ∀ i, 0 < z i := by
  refine hconn (fun i => 0 < z i) ?_ hp
  intro i j hij hj
  have hi : 0 < (C *ᵥ z) i :=
    (mul_pos ((hc i j).lt_of_ne hij.symm) hj).trans_le
      (Finset.single_le_sum (f := fun k => C i k * z k)
        (fun k _ => mul_nonneg (hc i k) (hz k)) (Finset.mem_univ j))
  refine (hz i).lt_of_ne ?_
  intro hzero
  rw [he, Pi.smul_apply, ← hzero, smul_zero] at hi
  exact lt_irrefl _ hi

/-- A maximal eigenvector of C has full support when the directed graph
is connected and the weighted spectral bound holds. -/
theorem weighted_perron (hB : B.PosDef) (hb : ∀ i j, 0 ≤ B i j)
    (hc : ∀ i j, 0 ≤ C i j)
    (hconn : ∀ P : α → Prop, (∀ i j, C i j ≠ 0 → P j → P i) → (∃ i, P i) → ∀ i, P i)
    (hd : (l • B - B * C).PosSemidef) (v : α → ℝ) (hv : v ≠ 0)
    (he : C *ᵥ v = l • v) : ∀ i, v i ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hz := propagate_support hc hconn _ (fun _ => abs_nonneg _) ⟨j, abs_pos.mpr hj⟩
    (weighted_abs hB hb hc hd v he)
  exact fun i => abs_pos.mp (hz i)

/-- The positive part v + |v| is either zero or strictly positive.
The full-support property excludes zeros in v itself. -/
theorem weighted_sign (hB : B.PosDef) (hb : ∀ i j, 0 ≤ B i j)
    (hc : ∀ i j, 0 ≤ C i j)
    (hconn : ∀ P : α → Prop, (∀ i j, C i j ≠ 0 → P j → P i) → (∃ i, P i) → ∀ i, P i)
    (hd : (l • B - B * C).PosSemidef) (v : α → ℝ) (hv : v ≠ 0)
    (he : C *ᵥ v = l • v) : (∀ i, 0 < v i) ∨ (∀ i, v i < 0) := by
  by_cases h : ∃ j, 0 < v j
  · left
    obtain ⟨j, hj⟩ := h
    let z : α → ℝ := fun i => |v i|
    have hpos : ∀ i, 0 ≤ (v + z) i := by
      intro i
      change 0 ≤ v i + |v i|
      linarith [neg_le_abs (v i)]
    have htop : C *ᵥ (v + z) = l • (v + z) := by
      rw [mulVec_add, he, smul_add, show C *ᵥ z = l • z from weighted_abs hB hb hc hd v he]
    have hfull := propagate_support hc hconn (v+z) hpos
      ⟨j, add_pos hj (abs_pos.mpr hj.ne')⟩ htop
    intro i
    by_contra! hle
    have hi := hfull i
    simp [z, abs_of_nonpos hle] at hi
  · right
    push Not at h
    exact fun i => (h i).lt_of_ne (weighted_perron hB hb hc hconn hd v hv he i)

end Haldane.Model.Minor
