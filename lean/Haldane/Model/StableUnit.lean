import Haldane.Model.StableBlur

/-! The identity strand operator and scalar multiples of stable operators. -/
noncomputable section
namespace Haldane.Stable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identity symbol factors into the pairings of the two slots at each strand. -/
theorem symbol_one (x y : ι → ℂ × ℂ) :
    symbol (1 : Matrix (Finset ι) (Finset ι) ℂ) x y =
    ∏ i, ((x i).2 * (y i).1 + (x i).1 * (y i).2) := by
  rw [Fintype.prod_add]
  simp only [symbol, Matrix.one_apply, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold mon
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl S]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [hi]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.mem_compl.mp hi]

theorem Interior.pairing_ne_zero {a b : ℂ × ℂ} (ha : Interior a) (hb : Interior b) :
    a.2 * b.1 + a.1 * b.2 ≠ 0 := by
  intro he
  have h : 0 < (a.2/a.1 + b.2/b.1).im := by
    rw [Complex.add_im]
    exact add_pos ha.im_div hb.im_div
  rw [div_add_div _ _ ha.fst_ne hb.fst_ne, he, zero_div,
    Complex.zero_im] at h
  exact lt_irrefl _ h

theorem stable_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsStable (1 : Matrix (Finset ι) (Finset ι) ℂ) := by
  refine stable_of_interior _ fun x y hx hy => ?_
  rw [symbol_one]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (hx i).pairing_ne_zero (hy i)

variable {D : Matrix (Finset ι) (Finset ι) ℂ}

theorem symbol_smul (z : ℂ) (x y : ι → ℂ × ℂ) :
    symbol (z • D) x y = z * symbol D x y := by
  simp only [symbol, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem Strict.smul (hd : Strict D) {z : ℂ} (hz : z ≠ 0) : Strict (z • D) := by
  intro x y hx hy
  rw [symbol_smul]
  exact mul_ne_zero hz (hd x y hx hy)

/-- Scaling preserves the closed class. This includes scaling by zero. -/
theorem IsStable.smul (hd : IsStable D) (z : ℂ) : IsStable (z • D) := by
  let s := {M : Matrix (Finset ι) (Finset ι) ℂ | Strict M}
  have h : Set.MapsTo (fun a : ℂ => a • D) {0}ᶜ (closure s) := by
    intro a ha
    have hstrict : Set.MapsTo (fun M => a • M) s s :=
      fun _ hm => Strict.smul hm ha
    exact hstrict.closure (continuous_id.const_smul a) hd
  exact h.closure_left (continuous_id.smul continuous_const) isClosed_closure
    (dense_compl_singleton (0 : ℂ) z)

end Haldane.Stable
