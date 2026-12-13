import Haldane.Law

/-! Inversion of a certified lower purity. The two branches use the same
intermediate value argument but different comparisons with the true head. -/
noncomputable section
namespace Haldane

/-- A tested upper endpoint gives an exact parameter in the interval.
The sign at zero is strict as long as the probability law is not a singleton. -/
private theorem inverse_root {p u : ℝ} (hp : p < 1) (hu : 0 < u)
    (g : ℝ → ℝ) (hg : Continuous g) (ht : 1 + u * g u ≤ p * (1 + u) ^ 2) :
    ∃ v : ℝ, 0 < v ∧ v ≤ u ∧ p = (1 + v * g v) / (1 + v) ^ 2 := by
  let f (t : ℝ) := p * (1 + t) ^ 2 - (1 + t * g t)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < 0 := by simpa [f] using sub_neg.mpr hp
  have hᵤ : 0 ≤ f u := sub_nonneg.mpr ht
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc hu.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f u) from ⟨h₀.le, hᵤ⟩)
  have hv₀ : 0 < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact h₀.ne he)
  exact ⟨v, hv₀, hv.2, (eq_div_iff (by positivity)).mpr (sub_eq_zero.mp he)⟩

/-- In the fixed-ratio branch, the comparison quadratic is strictly
increasing on the nonnegative half-line. -/
private theorem fixed_head (d : Law) {v g : ℝ} (hv : 0 < v) (hg : 0 < g)
    (hg₁ : g ≤ 1) (hcap : ∀ i, d.b i ≤ g * d.x)
    (he : d.moment 2 = (1 + v * g) / (1 + v) ^ 2) :
    1 / (1 + v) ≤ d.x := by
  let z := 1 / (1 + v)
  have hz : 0 < z := by unfold z; positivity
  have hp : z ^ 2 + g * z * (1 - z) = d.moment 2 := by
    rw [he]
    unfold z
    field_simp
    ring
  have hle := hp.le.trans (d.moment_le_cap hcap)
  change z ≤ d.x
  by_contra! h
  have h₁ := sub_pos.mpr h
  have h₂ := sub_nonneg.mpr hg₁
  have hx := d.xpos
  have hpos : 0 < (z - d.x) * ((1 - g) * (z + d.x) + g) := by positivity
  linarith only [hpos, hle]

/-- The lower-purity certificate controls both the exact inverse parameter
and the head needed for the moment comparison. -/
theorem exact_inverse (d : Law) {u g : ℝ} (hc : Cap d u g) (hd : d.moment 2 < 1) :
    ∃ v h : ℝ, 0 < v ∧ v ≤ u ∧ 0 < h ∧ h ≤ 1 ∧
      (h = g ∨ (h = v / 3 ∧ g = u / 3)) ∧
      1 / (1 + v) ≤ d.x ∧ d.moment 2 = (1 + v * h) / (1 + v) ^ 2 := by
  obtain ⟨hu, hg, hg₁, hcase, ht⟩ := hc
  rcases hcase with ⟨rfl, hu₃⟩ | hcap
  · obtain ⟨v, hv, hvu, he⟩ := inverse_root hd hu (fun t => t / 3) (by fun_prop) ht
    have hv₃ := hvu.trans_lt hu₃
    have hp : P v ≤ d.moment 2 := by
      rw [he]
      unfold P
      exact le_of_eq (by ring)
    refine ⟨v, v / 3, hv, hvu, by positivity, by linarith, Or.inr ⟨rfl, rfl⟩, ?_, he⟩
    rw [div_le_iff₀ (by positivity), mul_comm d.x]
    exact d.head_of_purity hv.le hv₃ hp
  · obtain ⟨v, hv, hvu, he⟩ := inverse_root hd hu (fun _ => g) continuous_const ht
    exact ⟨v, g, hv, hvu, hg, hg₁, Or.inl rfl, fixed_head d hv hg hg₁ hcap he, he⟩

end Haldane
