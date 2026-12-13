import Haldane.Basic

/-!
# A two-row Gram minor

The diagonal weights need only be nonnegative. Summing over ordered
pairs gives twice the determinant and permits retaining any chosen pair
of distinct eigenmodes, with both orders counted.
-/
namespace Haldane.Model.Minor

variable {ι : Type} [Fintype ι]

/-- Cauchy–Binet for the two rows weighted by the square roots of `w`.
The formula itself holds with weights of either sign. -/
theorem minor_identity (w x y : ι → ℝ) :
    (∑ i, ∑ j, w i * w j * (x i * y j - x j * y i)^2) =
      2 * ((∑ i, w i * x i ^ 2) * (∑ i, w i * y i ^ 2) -
        (∑ i, w i * x i * y i)^2) := by
  have expand (i j : ι) :
      w i * w j * (x i * y j - x j * y i)^2 =
        w i * x i^2 * (w j * y j^2) + w i * y i^2 * (w j * x j^2) -
        2 * (w i * x i * y i) * (w j * x j * y j) := by ring
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Retaining one unordered pair gives a lower bound on the entire minor. -/
theorem minor_lower (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (i j : ι) (hne : i ≠ j) :
    w i * w j * (x i * y j - x j * y i)^2 ≤
      (∑ k, w k * x k ^ 2) * (∑ k, w k * y k ^ 2) - (∑ k, w k * x k * y k)^2 := by
  classical
  let d (a b : ι) := w a * w b * (x a * y b - x b * y a)^2
  have hd (a b : ι) : 0 ≤ d a b :=
    mul_nonneg (mul_nonneg (hw a) (hw b)) (sq_nonneg _)
  have row (a b : ι) : d a b ≤ ∑ c, d a c :=
    Finset.single_le_sum (f := d a) (fun c _ => hd a c) (Finset.mem_univ b)
  have both : (∑ a ∈ ({i, j} : Finset ι), ∑ b, d a b) ≤ ∑ a, ∑ b, d a b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => Finset.sum_nonneg fun b _ => hd a b)
  rw [Finset.sum_pair hne] at both
  have h := (add_le_add (row i j) (row j i)).trans both
  rw [show d j i = d i j by unfold d; ring] at h
  unfold d at h
  rw [minor_identity] at h
  linarith only [h]

theorem diag_upper (w x : ι → ℝ) {b : ℝ} (hw : ∀ i, w i ≤ b) :
    (∑ i, w i * x i ^ 2) ≤ b * ∑ i, x i ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)

end Haldane.Model.Minor
