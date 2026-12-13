import Haldane.Basic

/-!
# Removing bond fields by reflection

A positive penalty per nonzero field replaces the compactness and minimal-support
arguments. A near-minimizer of the penalized energy has no fields, since cutting
through a nonzero one lowers the average penalty by at least its unit price.
-/
noncomputable section
namespace Haldane.Model.Field

def nz (x : ℝ) : ℝ := if x = 0 then 0 else 1
def charge {n : ℕ} (b : Fin n → ℝ) : ℝ := ∑ i, nz (b i)
theorem nz_neg (x : ℝ) : nz (-x) = nz x := by simp [nz]

theorem charge_nonneg {n : ℕ} (b : Fin n → ℝ) : 0 ≤ charge b := by
  refine Finset.sum_nonneg fun i _ => ?_
  unfold nz
  split <;> norm_num

theorem of_reflection {V : Type} {n : ℕ}
    (weight : V → ℝ) (cost : (Fin n → ℝ) → V → ℝ)
    (pos : ∀ b v, 0 ≤ cost b v)
    (cuts : ∀ b v, b ≠ 0 → 0 < weight v →
      ∃ b₁ b₂ v₁ v₂, weight v₁ = weight v ∧ weight v₂ = weight v ∧
        charge b₁ + charge b₂ ≤ 2 * (charge b - 1) ∧
        cost b₁ v₁ + cost b₂ v₂ ≤ 2 * cost b v)
    (a : ℝ) (base : ∀ v, a * weight v ≤ cost 0 v)
    (b : Fin n → ℝ) (v : V) (hv : 0 < weight v) : a * weight v ≤ cost b v := by
  by_contra! h
  have ha : cost b v / weight v < a := (div_lt_iff₀ hv).mpr h
  let δ := (a - cost b v / weight v) / (charge b + 1)
  have hcharge := charge_nonneg b
  have hd : 0 < δ := div_pos (by linarith) (by linarith)
  have hcost : cost b v / weight v + δ * charge b < a := by
    have hδ : δ * (charge b + 1) = a - cost b v / weight v :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  let g := fun f w => cost f w / weight w + δ * charge f
  let X : Set ℝ := {x | ∃ f w, 0 < weight w ∧ g f w = x}
  have hb : BddBelow X := by
    refine ⟨0, ?_⟩
    rintro x ⟨f, w, hw, rfl⟩
    exact add_nonneg (div_nonneg (pos f w) hw.le) (mul_nonneg hd.le (charge_nonneg f))
  have hm (f : Fin n → ℝ) (w : V) (hw : 0 < weight w) : sInf X ≤ g f w :=
    csInf_le hb ⟨f,w,hw,rfl⟩
  have hX : X.Nonempty := ⟨_, b, v, hv, rfl⟩
  have hx : sInf X < min a (sInf X + δ) :=
    lt_min ((hm b v hv).trans_lt hcost) (lt_add_of_pos_right _ hd)
  obtain ⟨_, ⟨f,w,hw,rfl⟩, hx⟩ := exists_lt_of_csInf_lt hX hx
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hx
  have hf : f ≠ 0 := by
    rintro rfl
    have : a ≤ cost 0 w / weight w := (le_div_iff₀ hw).mpr (base w)
    dsimp [g] at h₁
    linarith [mul_nonneg hd.le (charge_nonneg (0 : Fin n → ℝ))]
  obtain ⟨f₁,f₂,w₁,w₂,hw₁,hw₂,hq,hc⟩ := cuts f w hf hw
  have h₃ := hm f₁ w₁ (hw₁.symm ▸ hw)
  have h₄ := hm f₂ w₂ (hw₂.symm ▸ hw)
  dsimp only [g] at h₂ h₃ h₄
  rw [hw₁] at h₃
  rw [hw₂] at h₄
  have hc' := div_le_div_of_nonneg_right hc hw.le
  rw [add_div, mul_div_assoc] at hc'
  linarith only [h₂,h₃,h₄,hc',mul_le_mul_of_nonneg_left hq hd.le]

end Haldane.Model.Field
