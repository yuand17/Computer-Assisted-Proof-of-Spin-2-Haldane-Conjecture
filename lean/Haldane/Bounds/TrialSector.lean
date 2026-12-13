import Haldane.Bounds.TrialSectorLadder
import Haldane.Model.SpinCharge
import Haldane.Model.SpinSymmetry
import Haldane.Model.Levels

/-!
# The zero-magnetization sector contains a ground vector

The physical energy check on ten sites only tests rows of total digit sum
twenty. The reduction proved here applies to every eigenvalue, at every
length at least two. It uses total-spin commutation and integer magnetic
weights, independently of any lower bound on the gap.
-/

noncomputable section
namespace Haldane.Bounds
open Matrix CertifiedGaps Haldane.Model

private abbrev Config (n : ℕ) := Fin n → Fin 5
private abbrev RingMat (n : ℕ) := Matrix (Config n) (Config n) ℂ

private def toMagnetic (n : ℕ) : RingMat n ≃⋆ₐ[ℂ] RingMat n :=
  (Unitary.conjStarAlgAut ℂ (RingMat n)
    ⟨piTensor fun _ : Fin n ↦ szBasis,
      Matrix.mem_unitaryGroup_iff'.mpr
        (piTensor_const_conjTranspose_mul_self szBasis szBasis_unitary)⟩).symm

private theorem toMagnetic_apply (n : ℕ) (X : RingMat n) :
    toMagnetic n X =
      (piTensor fun _ : Fin n ↦ szBasis)ᴴ * X * (piTensor fun _ : Fin n ↦ szBasis) := rfl

private theorem toMagnetic_site (n : ℕ) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    toMagnetic n (siteSum X n) = siteSum (szBasisᴴ * X * szBasis) n := by
  rw [toMagnetic_apply, siteSum, siteSum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := conj_siteOp (fun _ : Fin n ↦ szBasisᴴ)
    (fun _ => by rw [conjTranspose_conjTranspose, szBasis_unitary]) j X
  rw [conjTranspose_piTensor]
  simpa only [conjTranspose_conjTranspose] using h

private theorem toMagnetic_z (n : ℕ) :
    toMagnetic n (totalSpin n 2) = siteSum magneticZ n := by
  rw [totalSpin, toMagnetic_site, conj_z]

private theorem toMagnetic_plus (n : ℕ) :
    toMagnetic n (totalRaising n) = siteSum raising n := by
  have h : totalRaising n = siteSum (S 0 + Complex.I • S 1) n := by
    rw [totalRaising, totalSpin, totalSpin, siteSum, siteSum, siteSum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext σ τ
    simp only [Matrix.add_apply, Matrix.smul_apply, siteOp_apply]
    split_ifs <;> simp
  rw [h, toMagnetic_site, conj_plus]

private theorem toMagnetic_minus (n : ℕ) :
    toMagnetic n (totalLowering n) = (siteSum raising n)ᴴ := by
  rw [← raising_adjoint, ← toMagnetic_plus]
  exact map_star (toMagnetic n) _

/-- The digit sum differs from magnetic weight by twice the ring length. -/
theorem total_magnetic_diagonal (n : ℕ) :
    siteSum magneticZ n =
      diagonal (fun σ : Fin n → Fin 5 => (magnetization σ : ℂ)) := by
  have diag (a : Fin 5) : magneticZ a a = (a.val : ℂ) - 2 := by
    fin_cases a <;> norm_num [magneticZ]
  ext σ τ
  rw [siteSum, Matrix.sum_apply]
  by_cases h : σ = τ
  · subst τ
    simp [siteOp_apply, diag, magnetization, occupation, Finset.sum_sub_distrib,
      mul_comm]
  · rw [diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [siteOp_apply]
    split
    · next hoff =>
      have hne : σ j ≠ τ j := by
        intro he
        apply h
        funext i
        by_cases e : i = j
        · exact e.symm ▸ he
        · exact hoff i e
      exact diagonal_apply_ne _ hne
    · rfl

theorem magnetic_ladder_comm {n : ℕ} (hn : 2 ≤ n) :
    magneticHamiltonian n * siteSum raising n = siteSum raising n * magneticHamiltonian n ∧
    magneticHamiltonian n * (siteSum raising n)ᴴ =
      (siteSum raising n)ᴴ * magneticHamiltonian n := by
  have hh : toMagnetic n (model.hamiltonian n) = magneticHamiltonian n :=
    conj_spin_ring (by omega)
  have hc : model.hamiltonian n * totalRaising n = totalRaising n * model.hamiltonian n := by
    rw [totalRaising, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      (commutes_totalSpin hn 0).eq, (commutes_totalSpin hn 1).eq]
  constructor
  · simpa only [map_mul, hh, toMagnetic_plus] using congrArg (toMagnetic n) hc
  · simpa only [map_mul, hh, toMagnetic_minus] using
      congrArg (toMagnetic n) (commutes_lowering hn).eq.symm

/-- The spin algebra in the same basis used for the finite row tests. -/
theorem magnetic_ladder_relations (n : ℕ) :
    let Z := siteSum magneticZ n
    let A := siteSum raising n
    Z * A - A * Z = A ∧ Z * Aᴴ - Aᴴ * Z = -Aᴴ ∧
      A * Aᴴ - Aᴴ * A = (2 : ℂ) • Z := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_sub, map_mul, toMagnetic_z, toMagnetic_plus] using
      congrArg (toMagnetic n) (comm_zr n)
  · simpa only [map_sub, map_mul, map_neg, toMagnetic_z, toMagnetic_minus] using
      congrArg (toMagnetic n) (comm_zl n)
  · simpa only [map_sub, map_mul, map_smul, toMagnetic_z, toMagnetic_plus,
      toMagnetic_minus] using congrArg (toMagnetic n) (comm_rl n)

/-- Every energy occurs in the zero-magnetization sector. -/
theorem magnetic_neutral {n : ℕ} (hn : 2 ≤ n) (e : ℂ) (v : (Fin n → Fin 5) → ℂ)
    (hv : v ≠ 0) (he : magneticHamiltonian n *ᵥ v = e • v) :
    ∃ w : (Fin n → Fin 5) → ℂ, w ≠ 0 ∧ magneticHamiltonian n *ᵥ w = e • w ∧
      ∀ i, magnetization i ≠ 0 → w i = 0 := by
  obtain ⟨hR, hL⟩ := magnetic_ladder_comm hn
  obtain ⟨hzr, hzl, hrl⟩ := magnetic_ladder_relations n
  exact ladder_zero _ _ _ magnetization (total_magnetic_diagonal n)
    (by rw [total_magnetic_diagonal]; exact (commutes_magnetization hn).eq)
    hR hL hzr hzl hrl e v hv he

end Haldane.Bounds

namespace Haldane.Model
open Matrix CertifiedGaps

/-- Each ordered level occurs at zero magnetization. This statement only
asserts occurrence, without identifying full and sector multiplicities. -/
theorem neutral_exists_level {L : ℕ} (hL : 2 ≤ L) {i : ℕ} (hi : i < 5^L) :
    ∃ v : (Fin L → Fin 5) → ℂ, v ≠ 0 ∧
      magneticHamiltonian L *ᵥ v = (levels model L i : ℂ) • v ∧
      ∀ σ, magnetization σ ≠ 0 → v σ = 0 := by
  let j := levelIndex L ⟨i, hi⟩
  have hj : model.spectrum L j = levels model L i := (levels_eq model hi).symm
  have hH := magneticHamiltonian_isHermitian L
  let v : (Fin L → Fin 5) → ℂ := ⇑(hH.eigenvectorBasis j)
  have hv : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero j)
  have he : magneticHamiltonian L *ᵥ v = (levels model L i : ℂ) • v := by
    have he' := hH.mulVec_eigenvectorBasis j
    rw [magnetic_spectrum (by omega : L ≠ 1), hj] at he'
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at he'
    exact he'
  exact Bounds.magnetic_neutral hL _ v hv he

/-- In the original basis a charge-one sector eigenvector is a nonzero
joint eigenvector of energy and the third component of total spin. -/
theorem lift_charge_one {L : ℕ} (hL : 2 ≤ L) {e : ℝ} {v : (Fin L → Fin 5) → ℂ}
    (hv : v ≠ 0) (he : magneticHamiltonian L *ᵥ v = (e : ℂ) • v)
    (hq : ∀ σ, magnetization σ ≠ 1 → v σ = 0) :
    ∃ w : (Fin L → Fin 5) → ℂ, w ≠ 0 ∧ model.hamiltonian L *ᵥ w = (e : ℂ) • w ∧
      totalSpin L 2 *ᵥ w = w := by
  let U := piTensor fun _ : Fin L ↦ szBasis
  have hU : Uᴴ * U = 1 := piTensor_const_conjTranspose_mul_self szBasis szBasis_unitary
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have act {A B : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ} (h : Uᴴ * A * U = B) :
      A *ᵥ U *ᵥ v = U *ᵥ B *ᵥ v := by
    rw [mulVec_mulVec, mulVec_mulVec, ← h, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have hz : Uᴴ * totalSpin L 2 * U = siteSum magneticZ L := Bounds.toMagnetic_z L
  refine ⟨U *ᵥ v, ?_, ?_, ?_⟩
  · intro hu
    have h := congrArg (fun w ↦ Uᴴ *ᵥ w) hu
    exact hv (by simpa only [mulVec_mulVec, hU, one_mulVec, mulVec_zero] using h)
  · rw [act (conj_spin_ring (by omega : L ≠ 1)), he, mulVec_smul]
  · rw [act hz, Bounds.total_magnetic_diagonal]
    congr 1
    funext σ
    rw [mulVec_diagonal]
    by_cases hm : magnetization σ = 1
    · simp [hm]
    · simp [hq σ hm]

end Haldane.Model

namespace Haldane.Bounds
open Matrix Haldane.Model

/-- Ground-level specialization. The index is the true lowest eigenvalue
of the full periodic Hamiltonian, with no sector restriction. -/
theorem neutral_ground (n : ℕ) (hn : 2 ≤ n) :
    ∃ ψ : (Fin n → Fin 5) → ℂ, ψ ≠ 0 ∧
      magneticHamiltonian n *ᵥ ψ = (levels model n 0 : ℂ) • ψ ∧
      ∀ σ, ψ σ ≠ 0 → ∑ i, (σ i).val = 2*n := by
  obtain ⟨w, hw, hew, hq⟩ := neutral_exists_level hn (i := 0) (by positivity)
  refine ⟨w, hw, hew, fun σ hσ => ?_⟩
  have hz : magnetization σ = 0 := by_contra fun h => hσ (hq σ h)
  unfold magnetization occupation at hz
  dsimp only at hz
  omega

end Haldane.Bounds
