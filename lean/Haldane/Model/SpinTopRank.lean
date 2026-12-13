import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases

/-!
# Head and first tail degeneracies of a Hermitian transfer matrix

A possible extra eigenvector at the triplet level carries the same
charge as the neutral member of the triplet. Independence in that sector
is therefore checked separately.
-/
namespace Haldane.Model
open Matrix WithLp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem independent_four (Z : Matrix ι ι ℂ) (u v w x : ι → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hx : ¬ ∃ z : ℂ, x = z • v)
    (hzu : Z *ᵥ u = u) (hzv : Z *ᵥ v = 0) (hzw : Z *ᵥ w = -w) (hzx : Z *ᵥ x = 0) :
    LinearIndependent ℂ ![u, v, w, x] := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g hg
  rw [Fin.sum_univ_four] at hg
  change g 0 • u + g 1 • v + g 2 • w + g 3 • x = 0 at hg
  have hdiff := congrArg (fun y ↦ Z *ᵥ y) hg
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, hzu, hzv, hzw,
    hzx, smul_zero, add_zero, smul_neg, ← sub_eq_add_neg, sub_eq_zero] at hdiff
  have hsum := congrArg (fun y ↦ Z *ᵥ y) hdiff
  simp only [Matrix.mulVec_smul, hzu, hzw, smul_neg] at hsum
  have h00 : (2 : ℂ) • (g 0 • u) = 0 := by
    rw [two_smul]
    rw [← hdiff] at hsum
    exact eq_neg_iff_add_eq_zero.mp hsum
  have h0 : g 0 = 0 := by simpa [hu] using h00
  have h2 : g 2 = 0 := by simpa [h0, hw] using hdiff.symm
  rw [h0, h2, zero_smul, zero_smul, zero_add, add_zero] at hg
  have h3 : g 3 = 0 := by
    by_contra hne
    apply hx
    refine ⟨(g 3)⁻¹ * (-g 1), ?_⟩
    rw [mul_smul, eq_inv_smul_iff₀ hne, neg_smul]
    exact eq_neg_of_add_eq_zero_right hg
  have h1 : g 1 = 0 := by simpa [h3, hv] using hg
  intro i
  fin_cases i <;> assumption

/-- The three charges +1, 0, −1 and one further independent neutral
state at a common eigenvalue give multiplicity at least four. -/
theorem four_finrank (H Z : Matrix ι ι ℂ) {e : ℂ} (u v w x : ι → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hx : ¬ ∃ z : ℂ, x = z • v)
    (h₁ : H *ᵥ u = e • u) (h₂ : H *ᵥ v = e • v)
    (h₃ : H *ᵥ w = e • w) (h₄ : H *ᵥ x = e • x)
    (hzu : Z *ᵥ u = u) (hzv : Z *ᵥ v = 0) (hzw : Z *ᵥ w = -w) (hzx : Z *ᵥ x = 0) :
    4 ≤ Module.finrank ℂ (Module.End.eigenspace H.toEuclideanLin e) := by
  let V := Module.End.eigenspace H.toEuclideanLin e
  let y : Fin 4 → (ι → ℂ) := ![u, v, w, x]
  have hy (i : Fin 4) : toLp 2 (y i) ∈ V := by
    have h : H *ᵥ y i = e • y i := by
      fin_cases i <;> simp [y, h₁, h₂, h₃, h₄]
    exact Module.End.mem_eigenspace_iff.mpr (congrArg (toLp 2) h)
  let f : Fin 4 → V := fun i ↦ ⟨toLp 2 (y i), hy i⟩
  have hf : LinearIndependent ℂ f := by
    apply LinearIndependent.of_comp (((WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap).comp V.subtype)
    exact independent_four Z u v w x hu hv hw hx hzu hzv hzw hzx
  simpa using hf.fintype_card_le_finrank

/-- The second, third and fourth entries in descending order coincide.
The proof allows either a simple head strictly above c or a head tied
with the three largest tail entries. -/
theorem top_rank {T : Matrix ι ι ℂ} (hT : T.IsHermitian) (c : ℝ)
    (hs : ∀ (e f : ℝ), c < e → c < f → ∀ v w : ι → ℂ, v ≠ 0 → w ≠ 0 →
      T *ᵥ v = (e : ℂ) • v → T *ᵥ w = (f : ℂ) • w → ∃ z : ℂ, w = z • v)
    (hm : ((∃ i, c < hT.eigenvalues i) ∧
      3 ≤ Module.finrank ℂ (Module.End.eigenspace T.toEuclideanLin (c : ℂ))) ∨
      4 ≤ Module.finrank ℂ (Module.End.eigenspace T.toEuclideanLin (c : ℂ)))
    (i j k : Fin (Fintype.card ι)) (hi : i.val = 1) (hj : j.val = 2) (hk : k.val = 3) :
    hT.eigenvalues₀ i = hT.eigenvalues₀ j ∧ hT.eigenvalues₀ j = hT.eigenvalues₀ k := by
  let n := Fintype.card ι
  let α : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hα (a : Fin n) : hT.eigenvalues (α a) = hT.eigenvalues₀ a := by
    change hT.eigenvalues₀ (α.symm (α a)) = _
    rw [α.symm_apply_apply]
  have hu : hT.eigenvalues₀ i ≤ c := by
    by_contra! h
    let a : Fin (Fintype.card ι) := ⟨0, by omega⟩
    have hai : a < i := Fin.lt_def.mpr (by simp [a, hi])
    have ha := h.trans_le (hT.eigenvalues₀_antitone hai.le)
    rw [← hα] at h ha
    let B := hT.eigenvectorBasis
    have hli : LinearIndependent ℂ B := B.orthonormal.linearIndependent
    obtain ⟨z, hz⟩ := hs _ _ ha h (B (α a)).ofLp (B (α i)).ofLp
      ((ofLp_eq_zero 2).ne.2 (hli.ne_zero _)) ((ofLp_eq_zero 2).ne.2 (hli.ne_zero _))
      (by rw [Complex.coe_smul]; exact hT.mulVec_eigenvectorBasis _)
      (by rw [Complex.coe_smul]; exact hT.mulVec_eigenvectorBasis _)
    apply hai.ne'
    apply α.injective
    apply hli.eq_of_smul_apply_eq_smul_apply 1 z _ _ one_ne_zero
    rw [one_smul]
    exact (ofLp_injective 2) hz
  let s := Finset.univ.filter (fun a ↦ hT.eigenvalues₀ a = c)
  let t := Finset.univ.filter (fun a ↦ c ≤ hT.eigenvalues₀ a)
  have hc : s.card = Module.finrank ℂ (Module.End.eigenspace T.toEuclideanLin (c : ℂ)) := by
    have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr hT
    rw [← h.card_filter_eigenvalues_eq finrank_euclideanSpace]
    refine Finset.card_equiv (Equiv.refl _) fun a ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.refl_apply]
    exact Complex.ofReal_inj.symm
  have hst : s ⊆ t := fun a ha => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.ge⟩
  have h4 : 4 ≤ t.card := by
    rw [← hc] at hm
    rcases hm with ⟨⟨a, ha⟩, h3⟩ | h4
    · obtain ⟨b, rfl⟩ := α.surjective a
      rw [hα] at ha
      have hlt : s.card < t.card := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hst).mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.le⟩,
          fun h => ha.ne' (Finset.mem_filter.mp h).2⟩)
      omega
    · exact h4.trans (Finset.card_le_card hst)
  have hl : c ≤ hT.eigenvalues₀ k := by
    by_contra! h
    have hle : t.card ≤ (Finset.range 3).card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ (Fin.val_injective.injOn)
      intro a ha
      apply Finset.mem_range.mpr
      have he := (Finset.mem_filter.mp ha).2
      by_contra! hge
      have hka : k ≤ a := Fin.le_def.mpr (by omega)
      exact h.not_ge (he.trans (hT.eigenvalues₀_antitone hka))
    rw [Finset.card_range] at hle
    omega
  have hij := hT.eigenvalues₀_antitone (show i ≤ j by omega)
  have hjk := hT.eigenvalues₀_antitone (show j ≤ k by omega)
  exact ⟨(hu.trans (hl.trans hjk)).antisymm hij, (hij.trans (hu.trans hl)).antisymm hjk⟩

end Haldane.Model
