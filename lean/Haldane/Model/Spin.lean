import CertifiedGaps.Ring.Gap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Spin two as a reflection-positive ring

Use the real, Hilbert–Schmidt orthonormal basis of symmetric traceless
three-by-three tensors

* A = (xx − yy)/√2, B = (xy + yx)/√2,
* C = (xz + zx)/√2, D = (yz + zy)/√2,
* E = (2zz − xx − yy)/√6.

In this basis the three matrices i Sᵅ are real skew matrices. This is
precisely the factorization required by the spatial transfer argument
of `CertifiedGaps.RPRing`. The following identities are exact over ℝ and ℂ.
-/

noncomputable section
namespace Haldane.Model

open Matrix CertifiedGaps
open scoped Kronecker

/-- Generators of rotations on the five quadrupoles, in the order x,y,z. -/
def G : Fin 3 → Matrix (Fin 5) (Fin 5) ℝ := ![
  !![0, 0,  0, -1, 0;
     0, 0,  1,  0, 0;
     0, -1, 0,  0, 0;
     1, 0,  0,  0, Real.sqrt 3;
     0, 0,  0, -Real.sqrt 3, 0],
  !![0, 0, -1,  0, 0;
     0, 0,  0, -1, 0;
     1, 0,  0,  0, -Real.sqrt 3;
     0, 1,  0,  0, 0;
     0, 0, Real.sqrt 3, 0, 0],
  !![0, 2,  0, 0, 0;
    -2, 0,  0, 0, 0;
     0, 0,  0, 1, 0;
     0, 0, -1, 0, 0;
     0, 0,  0, 0, 0]]

theorem G_transpose (a : Fin 3) : (G a)ᵀ = -G a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [G]

/-- The physical spin operators in units of ℏ. -/
def S (a : Fin 3) : Matrix (Fin 5) (Fin 5) ℂ :=
  of fun i j ↦ -Complex.I * (G a i j : ℂ)

theorem S_isHermitian (a : Fin 3) : (S a).IsHermitian := by
  ext i j
  have ht : G a j i = -G a i j := congrArg (fun M => M i j) (G_transpose a)
  simp [conjTranspose_apply, S, ht]

private theorem spin_mul (a b : Fin 3) (i j : Fin 5) :
    (S a * S b) i j = -((G a * G b) i j : ℂ) := by
  simp only [Matrix.mul_apply, S, Matrix.of_apply, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_mul]
  linear_combination ((G a i k : ℂ) * G b k j) * Complex.I_sq

private theorem spin_comm {a b c : Fin 3} (h : G a * G b - G b * G a = -G c) :
    S a * S b - S b * S a = Complex.I • S c := by
  ext i j
  have hc : (G a * G b) i j - (G b * G a) i j = -G c i j :=
    congrArg (fun M => M i j) h
  rw [Matrix.sub_apply, spin_mul, spin_mul, Matrix.smul_apply, S, Matrix.of_apply,
    smul_eq_mul, show -((G a * G b) i j : ℂ) - -((G b * G a) i j : ℂ) =
      -(((G a * G b) i j - (G b * G a) i j : ℝ) : ℂ) by push_cast; ring, hc]
  push_cast
  linear_combination (G c i j : ℂ) * Complex.I_sq

private theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

local macro "spin_entries" : tactic =>
  `(tactic| (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
      ring_nf <;> norm_num [sqrt3_sq]))

set_option maxHeartbeats 1000000 in
theorem comm_xy : S 0 * S 1 - S 1 * S 0 = Complex.I • S 2 := by
  apply spin_comm
  spin_entries

set_option maxHeartbeats 1000000 in
theorem comm_yz : S 1 * S 2 - S 2 * S 1 = Complex.I • S 0 := by
  apply spin_comm
  spin_entries

set_option maxHeartbeats 1000000 in
theorem comm_zx : S 2 * S 0 - S 0 * S 2 = Complex.I • S 1 := by
  apply spin_comm
  spin_entries

set_option maxHeartbeats 1500000 in
private theorem G_casimir :
    (∑ a, G a * G a) = (-6 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  rw [Fin.sum_univ_three]
  spin_entries

/-- The Casimir has value S(S+1) = 6. -/
theorem casimir : (∑ a, S a * S a) = (6 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [spin_mul]
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Matrix.sum_apply, G_casimir]
  by_cases h : i = j <;> simp [h]

/-- Unit antiferromagnetic exchange, with no additive constant. -/
def exchange : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ := ∑ a, S a ⊗ₖ S a

/-- A single five-state spin per cell and no field or anisotropy. -/
def model : RPRing (Fin 5) (Fin 3) where
  C := G
  o := 0
  C_symm a := .inr (G_transpose a)
  o_symm := transpose_zero

theorem bondMatrix_eq : model.bondMatrix = exchange := by
  rw [RPRing.bondMatrix, exchange]
  simp_rw [model.Dc_eq_of_refl rfl]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.neg_apply, kroneckerMap_apply, S, of_apply, RPRing.Cc, model, map_apply]
  linear_combination -((G a i k : ℂ) * G a j l) * Complex.I_sq

theorem exchange_isHermitian : exchange.IsHermitian := by
  rw [← bondMatrix_eq]
  exact model.bondMatrix_isHermitian

theorem hamiltonian_eq (L : ℕ) : model.hamiltonian L = ringHamiltonian exchange L := by
  have ho : model.oc = 0 := by ext i j; simp [RPRing.oc, model]
  rw [model.hamiltonian_eq_ringHamiltonian, bondMatrix_eq, ho, siteSum_zero, add_zero]

theorem hamiltonian_sum (L : ℕ) :
    model.hamiltonian L = ∑ j : Fin L, bondOp j (finRotate L j) exchange := by
  rw [hamiltonian_eq]
  rfl

/-- From this concrete exchange to all spatial trace inequalities by
the reflection-positive transfer construction and its Trotter limit. -/
theorem spatialMomentBounds (β : ℝ) (hβ : 0 < β) :
    SpatialMomentBounds (fun L ↦ model.partitionFunction L β) 2 :=
  model.spatialMomentBounds β hβ

end Haldane.Model
