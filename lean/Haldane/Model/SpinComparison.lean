import Haldane.Model.SpinSector
import Haldane.Model.Levels
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! The bottom of each magnetic block and the neutral-sector comparison. -/
noncomputable section
namespace Haldane.Model
open Matrix

def lastIndex (L : ℕ) (q : Fin (4*L+1)) : Fin (Fintype.card (Sector L q)) :=
  ⟨Fintype.card (Sector L q) - 1, by
    have hp := Fintype.card_pos_iff.mpr (sector_nonempty L q)
    omega⟩

/-- The spectral theorem orders eigenvalues in descending order. -/
def blockBottom (L : ℕ) (q : Fin (4*L+1)) : ℝ :=
  (magneticBlock_isHermitian L q).eigenvalues₀ (lastIndex L q)

def NeutralComparison (L : ℕ) (hL : 2 ≤ L) : Prop :=
  ∀ i : Fin (Fintype.card (Sector L (zeroCharge L))),
    i.val + 1 < Fintype.card (Sector L (zeroCharge L)) →
      blockBottom L (oneCharge L hL) ≤ (magneticBlock_isHermitian L (zeroCharge L)).eigenvalues₀ i

def FieldFloor (L : ℕ) : Prop :=
  ∀ (q : Fin (4*L+1)) (e : ℝ) (v : Sector L q → ℂ), v ≠ 0 →
    magneticBlock L q *ᵥ v = (e:ℂ) • v →
    levels model L 0 + 2*((q.val : ℝ)-2*L)^2 / L ≤ e

variable (L : ℕ) (q : Fin (4*L+1))

theorem blockBottom_index :
    ∃ i, (magneticBlock_isHermitian L q).eigenvalues i = blockBottom L q := by
  let e : Fin (Fintype.card (Sector L q)) ≃ Sector L q :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨e (lastIndex L q), ?_⟩
  unfold IsHermitian.eigenvalues blockBottom
  exact congrArg _ (e.symm_apply_apply _)

theorem blockBottom_attained :
    ∃ v : Sector L q → ℂ, v ≠ 0 ∧ magneticBlock L q *ᵥ v = (blockBottom L q : ℂ) • v := by
  obtain ⟨i,hi⟩ := blockBottom_index L q
  have h := magneticBlock_isHermitian L q
  refine ⟨⇑(h.eigenvectorBasis i), (WithLp.ofLp_eq_zero 2).ne.2
    (h.eigenvectorBasis.orthonormal.ne_zero i), ?_⟩
  rw [h.mulVec_eigenvectorBasis, hi, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem blockBottom_mem : blockBottom L q ∈ spectrum ℝ (magneticBlock L q) := by
  obtain ⟨i,hi⟩ := blockBottom_index L q
  rw [← hi]
  exact (magneticBlock_isHermitian L q).eigenvalues_mem_spectrum_real i

theorem blockBottom_le {e : ℝ} (he : e ∈ spectrum ℝ (magneticBlock L q)) :
    blockBottom L q ≤ e := by
  rw [(magneticBlock_isHermitian L q).spectrum_real_eq_range_eigenvalues] at he
  obtain ⟨i,rfl⟩ := he
  unfold blockBottom IsHermitian.eigenvalues
  apply (magneticBlock_isHermitian L q).eigenvalues₀_antitone
  rw [Fin.le_def, lastIndex]
  dsimp
  omega

private theorem rev_le : blockBottom L q.rev ≤ blockBottom L q := by
  apply blockBottom_le
  rw [← spectrum.algebraMap_mem_iff ℂ, Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← magneticBlock_charpoly_flip q, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
    spectrum.algebraMap_mem_iff]
  exact blockBottom_mem L q

theorem blockBottom_rev : blockBottom L q.rev = blockBottom L q :=
  (rev_le L q).antisymm (by simpa using rev_le L q.rev)

end Haldane.Model
