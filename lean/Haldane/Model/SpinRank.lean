import Haldane.Model.Levels
import Haldane.Model.SpinZ

/-! Passing from eigenspace dimensions to the first two ordered energies. -/
namespace Haldane.Model
open Matrix WithLp

/-- A one-dimensional ground eigenspace in the magnetic basis rules out
a repeated first entry in the ordered list, including multiplicity. -/
theorem simple_lowest {L : ℕ} (hL : 2 ≤ L)
    (h1 : ∀ v w : (Fin L → Fin 5) → ℂ, v ≠ 0 →
      magneticHamiltonian L *ᵥ v = (levels model L 0 : ℂ) • v →
      magneticHamiltonian L *ᵥ w = (levels model L 0 : ℂ) • w →
      ∃ c : ℂ, w = c • v) :
    levels model L 0 < levels model L 1 := by
  have hd : 1 < 5^L := by
    have := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 5) hL
    omega
  let i₀ := levelIndex L ⟨0, by omega⟩
  let i₁ := levelIndex L ⟨1, hd⟩
  have hne : i₁ ≠ i₀ := (levelIndex L).injective.ne (by simp)
  refine lt_of_le_of_ne (levels_mono model (Nat.zero_le 1) hd) ?_
  intro he
  let B := (magneticHamiltonian_isHermitian L).eigenvectorBasis
  have hli : LinearIndependent ℂ B := B.orthonormal.linearIndependent
  have hx (i : Fin L → Fin 5) (h : model.spectrum L i = levels model L 0) :
      magneticHamiltonian L *ᵥ (B i).ofLp = (levels model L 0 : ℂ) • (B i).ofLp := by
    dsimp only [B]
    rw [Complex.coe_smul, (magneticHamiltonian_isHermitian L).mulVec_eigenvectorBasis,
      magnetic_spectrum (by omega), h]
  obtain ⟨c, hc⟩ := h1 (B i₀).ofLp (B i₁).ofLp
    (fun h => hli.ne_zero i₀ ((ofLp_eq_zero _).mp h))
    (hx i₀ (levels_eq model _).symm) (hx i₁ ((levels_eq model hd).symm.trans he.symm))
  apply hne
  apply hli.eq_of_smul_apply_eq_smul_apply 1 c _ _ one_ne_zero
  rw [one_smul]
  exact (ofLp_injective 2) hc

/-- At most one list entry lies below the first excited level. -/
theorem first_le_of_finrank {L : ℕ} (hL : 2 ≤ L) {e : ℝ}
    (h : 3 ≤ Module.finrank ℂ (Module.End.eigenspace
      (model.hamiltonian L).toEuclideanLin (e : ℂ))) : levels model L 1 ≤ e := by
  rw [← levels_count] at h
  by_contra! he
  have hd : 1 < 5^L := by
    have := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 5) hL
    omega
  let a : Fin (5^L) := ⟨0, by omega⟩
  have hsub : Finset.univ.filter (fun i : Fin (5^L) ↦ levels model L i.val = e)
      ⊆ ({a} : Finset (Fin (5^L))) := by
    intro i hi
    apply Finset.mem_singleton.mpr
    apply Fin.ext
    change i.val = 0
    by_contra hi0
    exact he.not_ge ((levels_mono model (show 1 ≤ i.val by omega) i.isLt).trans_eq
      (Finset.mem_filter.mp hi).2)
  have := h.trans (Finset.card_le_card hsub)
  simp at this

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

private theorem last_eigenvalue (hA : A.IsHermitian) {c e : ℝ}
    (hb : ∀ i : Fin (Fintype.card ι), i.val + 1 < Fintype.card ι → c ≤ hA.eigenvalues₀ i)
    (he : e < c) (v : ι → ℂ) (hv : v ≠ 0) (hev : A *ᵥ v = (e : ℂ) • v) :
    (∃ i : Fin (Fintype.card ι), i.val + 1 = Fintype.card ι ∧ hA.eigenvalues₀ i = e) ∧
    Module.finrank ℂ (Module.End.eigenspace A.toEuclideanLin (e : ℂ)) = 1 := by
  let V := Module.End.eigenspace A.toEuclideanLin (e : ℂ)
  let x : V := ⟨toLp 2 v, Module.End.mem_eigenspace_iff.mpr (congrArg (toLp 2) hev)⟩
  have hx : x ≠ 0 := by
    intro h
    exact hv ((toLp_eq_zero 2).mp (congrArg Subtype.val h))
  let s := Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ hA.eigenvalues₀ i = e)
  have hc : s.card = Module.finrank ℂ V := by
    have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    unfold V
    rw [← hs.card_filter_eigenvalues_eq finrank_euclideanSpace]
    refine Finset.card_equiv (Equiv.refl _) fun i ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.refl_apply]
    exact Complex.ofReal_inj.symm
  have hpos : 0 < s.card :=
    hc.symm ▸ Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x, hx⟩
  have hlast (i : Fin (Fintype.card ι)) (hi : i ∈ s) : i.val + 1 = Fintype.card ι := by
    have hne : ¬ i.val + 1 < Fintype.card ι := fun h =>
      he.not_ge ((hb i h).trans_eq (Finset.mem_filter.mp hi).2)
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  refine ⟨⟨i, hlast i hi, (Finset.mem_filter.mp hi).2⟩, hc.symm.trans ?_⟩
  have hle : s.card ≤ 1 := Finset.card_le_one_iff.mpr fun {i j} hi hj =>
    Fin.ext (Nat.succ.inj ((hlast i hi).trans (hlast j hj).symm))
  omega

/-- If the second-lowest level is at least c, any two nonzero eigenvectors
strictly below c have the same energy and span the same line. -/
theorem span_of_last_only (hA : A.IsHermitian) {c e f : ℝ}
    (hb : ∀ i : Fin (Fintype.card ι), i.val + 1 < Fintype.card ι → c ≤ hA.eigenvalues₀ i)
    (he : e < c) (hf : f < c) (v w : ι → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hev : A *ᵥ v = (e : ℂ) • v) (hew : A *ᵥ w = (f : ℂ) • w) :
    e = f ∧ ∃ z : ℂ, w = z • v := by
  obtain ⟨⟨i, hi, hie⟩, hdim⟩ := last_eigenvalue hA hb he v hv hev
  obtain ⟨⟨j, hj, hjf⟩, _⟩ := last_eigenvalue hA hb hf w hw hew
  have hij : i = j := Fin.ext (Nat.succ.inj (hi.trans hj.symm))
  have hef := hie.symm.trans ((congrArg hA.eigenvalues₀ hij).trans hjf)
  refine ⟨hef, ?_⟩
  rw [← hef] at hew
  let V := Module.End.eigenspace A.toEuclideanLin (e : ℂ)
  let x : V := ⟨toLp 2 v, Module.End.mem_eigenspace_iff.mpr (congrArg (toLp 2) hev)⟩
  let y : V := ⟨toLp 2 w, Module.End.mem_eigenspace_iff.mpr (congrArg (toLp 2) hew)⟩
  have hx : x ≠ 0 := by
    intro h
    exact hv ((toLp_eq_zero 2).mp (congrArg Subtype.val h))
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hdim y
  exact ⟨z, (toLp_injective 2) (congrArg Subtype.val hz.symm)⟩

end Haldane.Model
