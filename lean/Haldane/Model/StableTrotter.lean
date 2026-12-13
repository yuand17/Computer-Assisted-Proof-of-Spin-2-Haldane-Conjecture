import Haldane.Model.StableMul
import Haldane.Model.StableEuler
import CertifiedGaps.Transfer.ProductLimit

/-!
# The product formula for matrices of stable strand symbols

Only the elementary Euler step has to be stable. For fixed nonnegative
time its step size is eventually in the required interval. Both the
product formula and intertwining with a rectangular matrix are exact
limit statements.
-/
noncomputable section
namespace Haldane.Stable
open NormedSpace Matrix Filter Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem stable_list_prod (l : List (Matrix (Finset ι) (Finset ι) ℂ))
    (h : ∀ M ∈ l, IsStable M) : IsStable l.prod := by
  induction l with
  | nil => exact stable_one ι
  | cons M l ih =>
    rw [List.prod_cons]
    exact (h M (by simp)).mul (ih (fun A ha => h A (by simp [ha])))

theorem stable_trotter {α : Type*} [Fintype α]
    (H : α → Matrix (Finset ι) (Finset ι) ℂ)
    (euler : ∀ a : α, ∀ t : ℝ, 0 ≤ t → t < 4 → IsStable (1 + (t:ℂ) • (-H a)))
    {r : ℝ} (hr : 0 ≤ r) :
    IsStable (exp ((-(r:ℂ)) • ∑ a, H a)) := by
  let l := (Finset.univ : Finset α).toList.map fun a => -H a
  have hsum : l.sum = -∑ a, H a := by
    unfold l
    rw [Finset.sum_map_toList, Finset.sum_neg_distrib]
  rw [neg_smul, ← smul_neg, ← hsum]
  have hlim : Tendsto (fun M : ℕ => r / (M:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine isClosed_closure.mem_of_tendsto
    (CertifiedGaps.tendsto_list_prod_one_add_smul_pow l r) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 4))] with M hM
  apply IsStable.pow
  apply stable_list_prod
  intro A ha
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hD
  exact euler _ _ (div_nonneg hr (by positivity)) hM

theorem exp_intertwine {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    {V : Matrix m n ℂ} (h : A * V = V * B) (t : ℝ) :
    exp ((t:ℂ) • A) * V = V * exp ((t:ℂ) • B) := by
  have step (s : ℂ) : (1+s • A) * V = V * (1+s • B) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, h]
  have power (s : ℂ) (k : ℕ) : (1+s • A)^k * V = V * (1+s • B)^k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, step, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, pow_succ]
  have hA : Tendsto (fun M : ℕ => (1+((t/M:ℝ):ℂ) • A)^M) atTop (𝓝 (exp ((t:ℂ) • A))) := by
    simpa using CertifiedGaps.tendsto_list_prod_one_add_smul_pow [A] t
  have hB : Tendsto (fun M : ℕ => (1+((t/M:ℝ):ℂ) • B)^M) atTop (𝓝 (exp ((t:ℂ) • B))) := by
    simpa using CertifiedGaps.tendsto_list_prod_one_add_smul_pow [B] t
  have f : Continuous (fun X : Matrix m m ℂ => X * V) :=
    continuous_id.matrix_mul continuous_const
  have g : Continuous (fun Y : Matrix n n ℂ => V * Y) :=
    continuous_const.matrix_mul continuous_id
  refine tendsto_nhds_unique ?_ ((g.tendsto _).comp hB)
  simpa only [Function.comp_def, power] using (f.tendsto _).comp hA

end Haldane.Stable
