import SpinGate
import SpinPhysical
import SpinSchedule

/-! Uniform isotropic spin two, periodic boundary and zero field. The
matrix is on the full complex configuration space, not a magnetization block.
Energies are divided by J, so the coupling has been normalized to one. -/
namespace SpinTwo.Chain
open Matrix Finset
noncomputable section

abbrev State (N : ℕ) := Fin N → Fin 5

def z (a : Fin 5) : ℝ := (a.val : ℝ) - 2
def up (a b : Fin 5) : ℝ :=
  if a.val = b.val + 1 then Real.sqrt ((4-(b.val : ℝ))*(b.val+1 : ℝ)) else 0

/-- Matrix element of Sz Sz + (S+ S- + S- S+)/2. -/
def bond (a b c d : Fin 5) : ℝ :=
  (if a = c ∧ b = d then z a*z b else 0) +
  (up a c*up d b + up c a*up b d)/2

theorem bond_symm (a b c d : Fin 5) : bond a b c d = bond c d a b := by
  unfold bond
  by_cases eq : a = c ∧ b = d
  · rw [eq.1, eq.2]
  · have rev : ¬ (c = a ∧ d = b) := by grind
    rw [ite_eq_right eq, ite_eq_right rev, add_comm (up a c*up d b)]

theorem bond_charge (a b c d : Fin 5) (h : bond a b c d ≠ 0) :
    a.val+b.val = c.val+d.val := by
  by_contra ne
  have diff : ¬ (a = c ∧ b = d) := by grind
  unfold bond up at h
  rw [ite_eq_right diff] at h
  split_ifs at h <;> first | omega | simp_all

def right {N : ℕ} (hN : 4 ≤ N) (i : Fin N) : Fin N :=
  if h : i.val+1 < N then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

theorem right_ne {N : ℕ} (hN : 4 ≤ N) (i : Fin N) : i ≠ right hN i := by
  unfold right
  split
  · intro e
    have a := congrArg Fin.val e
    simp at a
  · intro e
    have a := congrArg Fin.val e
    simp at a
    omega

variable {N : ℕ}

def entry (i j : Fin N) (s t : State N) : ℝ :=
  if ∀ k, k ≠ i → k ≠ j → s k = t k then bond (s i) (s j) (t i) (t j) else 0

def H (hN : 4 ≤ N) : Matrix (State N) (State N) ℂ :=
  Matrix.of fun s t => ((∑ i, entry i (right hN i) s t : ℝ) : ℂ)

theorem hermitian (hN : 4 ≤ N) : (H hN).IsHermitian := by
  unfold Matrix.IsHermitian
  ext s t : 1
  simp only [conjTranspose_apply, H, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold entry
  rw [bond_symm (t i) (t (right hN i))]
  split_ifs with h k k
  · rfl
  · exact (k (fun a l r => (h a l r).symm)).elim
  · exact (h (fun a l r => (k a l r).symm)).elim
  · rfl

def occupation (s : State N) := ∑ i, (s i).val

theorem entry_charge (s t : State N) (i j : Fin N) (ne : i ≠ j)
    (h : entry i j s t ≠ 0) : occupation s = occupation t := by
  unfold entry at h
  split at h
  next eq =>
    have pair := bond_charge _ _ _ _ h
    have rest : ∑ k ∈ (univ.erase i).erase j, (s k).val =
        ∑ k ∈ (univ.erase i).erase j, (t k).val := by
      apply sum_congr rfl
      intro k hk
      simp only [mem_erase, mem_univ, and_true] at hk
      rw [eq k hk.2 hk.1]
    unfold occupation
    have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    rw [← sum_erase_add _ (fun k => (s k).val) (mem_univ i),
      ← sum_erase_add _ (fun k => (t k).val) (mem_univ i),
      ← sum_erase_add _ (fun k => (s k).val) hj,
      ← sum_erase_add _ (fun k => (t k).val) hj, rest]
    omega
  next => contradiction

/-- Occupation differs from total magnetization by the constant 2N. -/
theorem charge_blocks (hN : 4 ≤ N) (s t : State N) (h : occupation s ≠ occupation t) :
    H hN s t = 0 := by
  simp only [H, Matrix.of_apply]
  have z : ∀ i : Fin N, entry i (right hN i) s t = 0 := by
    intro i
    by_contra ne
    exact h (entry_charge s t i _ (right_ne hN i) ne)
  simp [z]

/-- The full spectral data of this specific ring, including multiplicities. -/
def energy (hN : 4 ≤ N) := (hermitian hN).eigenvalues

theorem eigenvectors (hN : 4 ≤ N) (i : State N) :
    (H hN) *ᵥ ((hermitian hN).eigenvectorBasis i).ofLp =
      energy hN i • ((hermitian hN).eigenvectorBasis i).ofLp :=
  (hermitian hN).mulVec_eigenvectorBasis i

end
end SpinTwo.Chain
#print axioms SpinTwo.Chain.hermitian
#print axioms SpinTwo.Chain.charge_blocks
#print axioms SpinTwo.Chain.eigenvectors
