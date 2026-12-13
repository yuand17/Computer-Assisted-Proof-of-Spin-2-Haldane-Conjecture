import Haldane.Axes

/-! The two inverse tests. The cap parameter is one for spatial laws and
`exp (-B / w)` for a thermal law on a ring of length `2*w`. -/
noncomputable section
namespace Haldane
open Real

def Valid (p h u g : ℝ) : Prop :=
  0 < u ∧ 0 < g ∧ g ≤ 1 ∧
    ((g = u / 3 ∧ u < 3) ∨ h ≤ g) ∧ 1 + u * g ≤ p * (1 + u) ^ 2

theorem Valid.cap {p h u g : ℝ} (v : Valid p h u g) (d : Law)
    (hp : p ≤ d.moment 2) (hh : ∀ i, d.b i ≤ h * d.x) : Cap d u g := by
  obtain ⟨hu, hg, h1, hc, hi⟩ := v
  refine ⟨hu, hg, h1, hc.imp_right (fun e i => (hh i).trans
    (mul_le_mul_of_nonneg_right e d.xpos.le)), ?_⟩
  exact hi.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))

theorem valid_triple {q : ℝ} (h : ℝ) (hq : 0 < q) (h3 : q < 3) :
    Valid (P q) h q (q / 3) := by
  refine ⟨hq, by positivity, by linarith, Or.inl ⟨rfl, h3⟩, ?_⟩
  unfold P
  rw [div_mul_cancel₀ _ (by positivity)]
  exact le_of_eq (by ring)

/-- On the finite schedule we may use the fixed-size lower bound to
replace the unknown first-excited ratio by a numerical upper bound. -/
theorem Axes.fixed_cap {D : Data} (H : Axes D) {w : ℕ} {B p u g : ℝ}
    (hw : RingSize w) (hB : 0 < B) (v : Valid p (exp (-B / w)) u g) :
    Valid p (exp (-B * D.gap (2*w))) u g := by
  obtain ⟨hu,hg,hg1,hc,hi⟩ := v
  refine ⟨hu,hg,hg1, hc.imp_right (fun h => le_trans (exp_le_exp.mpr ?_) h), hi⟩
  have hf := H.floor hw.twice
  push_cast at hf
  have hw0 := hw.pos
  rw [show 2 / (2 * (w:ℝ)) = 1 / w by field_simp] at hf
  rw [show -B / (w:ℝ) = -B * (1 / w) by ring]
  exact mul_le_mul_of_nonpos_left hf (neg_nonpos.mpr hB.le)

end Haldane
