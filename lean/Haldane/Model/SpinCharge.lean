import Haldane.Model.SpinZ
import Haldane.Model.SpinBlocks

/-!
# Charge sectors of the spin-two ring

Each letter from 0 through 4 carries magnetization −2 through 2. The
occupation number is the sum of the letters. It differs from total
magnetization by the fixed offset 2L. This file proves block support
for the two-site exchange and the ring, including the closing bond.
-/

noncomputable section
open Matrix CertifiedGaps
open scoped Kronecker
namespace Haldane.Model

variable {L : ℕ}

/-- A nonzero matrix entry of the raising operator increases the occupation by one. -/
theorem raising_zero {a b : Fin 5} (h : a.val ≠ b.val + 1) : raising a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp [raising] at h ⊢

private theorem flip_zero {a b c d : Fin 5} (h : a.val + b.val ≠ c.val + d.val) :
    raising a c * raisingᴴ b d = 0 := by
  by_cases e : a.val = c.val + 1
  · have e' : d.val ≠ b.val + 1 := by omega
    rw [conjTranspose_apply, raising_zero e', star_zero, mul_zero]
  · rw [raising_zero e, zero_mul]

theorem magneticExchange_off {a b c d : Fin 5} (h : a.val + b.val ≠ c.val + d.val) :
    magneticExchange (a,b) (c,d) = 0 := by
  have h₁ : magneticZ a c * magneticZ b d = 0 := by
    by_cases e : a = c
    · have e' : b ≠ d := fun eb => h (by rw [e, eb])
      simp [magneticZ, e']
    · simp [magneticZ, e]
  have h₂ : raisingᴴ a c * raising b d = 0 := by
    rw [mul_comm]
    exact flip_zero (by omega)
  simp only [magneticExchange, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
    h₁, flip_zero h, h₂, add_zero, smul_zero]

/-- The total occupation, or total magnetization plus 2L. -/
def occupation (σ : Fin L → Fin 5) : Fin (4*L+1) :=
  ⟨∑ i, (σ i).val, by
    apply Nat.lt_succ_of_le
    calc
      ∑ i, (σ i).val ≤ ∑ _ : Fin L, 4 := Finset.sum_le_sum fun i _ => by
        have := (σ i).isLt
        omega
      _ = 4*L := by simp [Nat.mul_comm]⟩

def magnetization (σ : Fin L → Fin 5) : ℤ := ((occupation σ).val : ℤ) - 2*L

/-- An allowed change at a single bond preserves occupation on the full ring. -/
theorem occupation_eq_of_pair {j k : Fin L} (hjk : j ≠ k)
    {σ τ : Fin L → Fin 5} (off : ∀ i, i ≠ j → i ≠ k → σ i = τ i)
    (pair : (σ j).val + (σ k).val = (τ j).val + (τ k).val) :
    occupation σ = occupation τ := by
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  have split (x : Fin L → Fin 5) :
      (occupation x).val = (x j).val + (x k).val +
        ∑ i ∈ (Finset.univ.erase j).erase k, (x i).val := by
    change (∑ i, (x i).val) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hk,
      add_assoc]
  apply Fin.ext
  rw [split σ, split τ, pair]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hik, hi⟩ := Finset.mem_erase.mp hi
  rw [off i (Finset.mem_erase.mp hi).1 hik]

/-- A bond cannot transfer weight between distinct charge sectors. -/
theorem magneticBond_off {j k : Fin L} (hjk : j ≠ k) {σ τ : Fin L → Fin 5}
    (h : occupation σ ≠ occupation τ) : bondOp j k magneticExchange σ τ = 0 := by
  simp only [bondOp, of_apply]
  split
  · next off => exact magneticExchange_off fun h' => h (occupation_eq_of_pair hjk off h')
  · rfl

/-- Exact block support of the periodic Hamiltonian. -/
theorem magneticHamiltonian_off (hL : 2 ≤ L) (σ τ : Fin L → Fin 5)
    (h : occupation σ ≠ occupation τ) : magneticHamiltonian L σ τ = 0 := by
  rw [magneticHamiltonian, ringHamiltonian, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => magneticBond_off (ne_finRotate hL j) h

theorem commutes_magnetization (hL : 2 ≤ L) :
    Commute (magneticHamiltonian L) (diagonal (fun σ => (magnetization σ : ℂ))) := by
  change magneticHamiltonian L * _ = _ * magneticHamiltonian L
  ext σ τ
  rw [mul_diagonal, diagonal_mul]
  by_cases h : occupation σ = occupation τ
  · simp [magnetization, h, mul_comm]
  · rw [magneticHamiltonian_off hL σ τ h, mul_zero, zero_mul]

abbrev Sector (L : ℕ) (q : Fin (4*L+1)) := {σ : Fin L → Fin 5 // occupation σ = q}

def magneticBlock (L : ℕ) (q : Fin (4*L+1)) : Matrix (Sector L q) (Sector L q) ℂ :=
  blockAt (magneticHamiltonian L) occupation q

theorem magneticBlock_isHermitian (L : ℕ) (q : Fin (4*L+1)) :
    (magneticBlock L q).IsHermitian :=
  (magneticHamiltonian_isHermitian L).submatrix _

/-- The Gibbs trace used by the transfer argument equals the sum over
the magnetic blocks in the basis used by finite matrix calculations. -/
theorem partitionFunction_blocks (hL : 2 ≤ L) (β : ℝ) :
    model.partitionFunction L β = ∑ q, gibbsTrace (magneticBlock L q) β := by
  rw [← magnetic_gibbs (by omega : L ≠ 1)]
  exact gibbsTrace_blocks _ occupation (magneticHamiltonian_off hL) β

/-! ### Reversing the magnetization -/

def spinFlip (σ : Fin L → Fin 5) (i : Fin L) : Fin 5 := (σ i).rev

theorem occupation_flip (σ : Fin L → Fin 5) :
    occupation (spinFlip σ) = (occupation σ).rev := by
  apply Fin.ext
  apply Nat.add_right_cancel (m := (occupation σ).val)
  rw [Fin.rev_add_cast]
  change (∑ i, (σ i).rev.val) + (∑ i, (σ i).val) = _
  rw [← Finset.sum_add_distrib]
  simp only [Fin.rev_add_cast]
  simp [Nat.mul_comm]

private theorem raising_flip (i j : Fin 5) : raising i.rev j.rev = raisingᴴ i j := by
  fin_cases i <;> fin_cases j <;> norm_num [raising, Fin.rev, Complex.star_def]

private theorem z_flip (i j : Fin 5) : magneticZ i.rev j.rev = -magneticZ i j := by
  fin_cases i <;> fin_cases j <;> norm_num [magneticZ, Fin.rev]

theorem magneticExchange_flip (a b c d : Fin 5) :
    magneticExchange (a.rev,b.rev) (c.rev,d.rev) = magneticExchange (a,b) (c,d) := by
  have hl (i j : Fin 5) : raisingᴴ i.rev j.rev = raising i j := by
    rw [← raising_flip, Fin.rev_rev, Fin.rev_rev]
  simp only [magneticExchange, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
    z_flip, raising_flip, hl, neg_mul_neg]
  rw [add_comm (raisingᴴ a c * raising b d)]

theorem magneticHamiltonian_flip (σ τ : Fin L → Fin 5) :
    magneticHamiltonian L (spinFlip σ) (spinFlip τ) = magneticHamiltonian L σ τ := by
  simp only [magneticHamiltonian, ringHamiltonian, Matrix.sum_apply, spinFlip, bondOp,
    of_apply, Fin.rev_inj, magneticExchange_flip]

def flipSector (q : Fin (4*L+1)) : Sector L q ≃ Sector L q.rev where
  toFun x := ⟨spinFlip x.val, by rw [occupation_flip, x.property]⟩
  invFun x := ⟨spinFlip x.val, by rw [occupation_flip, x.property, Fin.rev_rev]⟩
  left_inv x := Subtype.ext (funext fun i => Fin.rev_rev (x.val i))
  right_inv x := Subtype.ext (funext fun i => Fin.rev_rev (x.val i))

/-- Opposite sectors have identical eigenvalues including multiplicity. -/
theorem magneticBlock_charpoly_flip (q : Fin (4*L+1)) :
    (magneticBlock L q).charpoly = (magneticBlock L q.rev).charpoly := by
  have h : reindex (flipSector q).symm (flipSector q).symm (magneticBlock L q.rev) =
      magneticBlock L q := by
    ext σ τ
    exact magneticHamiltonian_flip σ.val τ.val
  exact (congrArg Matrix.charpoly h).symm.trans (charpoly_reindex _ _)

private theorem gibbs_of_roots {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsTrace H β =
      (H.charpoly.roots.map (fun z : ℂ => Real.exp (-(β * RCLike.re z)))).sum := by
  rw [gibbsTrace_eq_sum hH, hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp only [Function.comp_def, RCLike.ofReal_re, Finset.sum]

theorem magneticBlock_gibbs_flip (q : Fin (4*L+1)) (β : ℝ) :
    gibbsTrace (magneticBlock L q) β = gibbsTrace (magneticBlock L q.rev) β := by
  rw [gibbs_of_roots (magneticBlock_isHermitian L q),
    gibbs_of_roots (magneticBlock_isHermitian L q.rev), magneticBlock_charpoly_flip q]

end Haldane.Model
