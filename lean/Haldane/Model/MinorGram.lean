import Haldane.Model.MinorKernel
import Haldane.Model.MinorOrder
import Haldane.Model.SpinGround

/-!
# The two-row argument for the actual spin-two heat matrix

On each fibre of the strand projection the eigenvector coordinates are
the magnetic coordinates multiplied by one nonzero real number. This is
enough for the principal-minor argument. In particular, it never needs
a choice of signs for the real orthonormal eigenvectors.
-/
noncomputable section
namespace Haldane.Model.Minor
open Matrix NormedSpace
variable {L : ℕ}
abbrev Idx (L : ℕ) (q : Fin (4*L+1)) := Fin (Fintype.card (Sector L q))

def heatWeight (q : Fin (4*L+1)) (i : Idx L q) : ℝ :=
  Real.exp (-(magneticBlock_isHermitian L q).eigenvalues₀ i)

theorem heatWeight_pos (q : Fin (4*L+1)) (i : Idx L q) : 0 < heatWeight q i :=
  Real.exp_pos _

theorem heatWeight_top (q : Fin (4*L+1)) (i : Idx L q) :
    heatWeight q i ≤ heatWeight q (lastIndex L q) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply (magneticBlock_isHermitian L q).eigenvalues₀_antitone
  rw [Fin.le_def, lastIndex]
  dsimp
  omega

def row (q : Fin (4*L+1)) (sign : (Fin L → Fin 5) → ℝ) (s : Finset (Strands L))
    (i : Idx L q) : ℝ :=
  if h : occupation (project s) = q then
    sign (project s) * normalize s * orth (real_block_hermitian L q) ⟨project s,h⟩ i
  else 0

theorem kernel_gram (hL : 2 ≤ L) (r : ℕ) (sign : (Fin L → Fin 5) → ℝ)
    (q : Fin (4*L+1)) (s t : Finset (Strands L))
    (hs : s.card = q.val) (ht : t.card = q.val) :
    kernel L r sign s t =
      (gram (heatWeight q) (row q sign s) (row q sign t) r : ℂ) := by
  have h₁ : occupation (project s) = q := Fin.ext ((occupation_project s).trans hs)
  have h₂ : occupation (project t) = q := Fin.ext ((occupation_project t).trans ht)
  let x : Sector L q := ⟨project s,h₁⟩
  let y : Sector L q := ⟨project t,h₂⟩
  rw [kernel, Matrix.of_apply, heat_restrict hL r q x y, real_block_heat_entry,
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [Finset.mul_sum, gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [row, h₁, h₂, dite_true, heatWeight, x, y]
  ring

theorem kernel_real (hL : 2 ≤ L) (r : ℕ) (sign : (Fin L → Fin 5) → ℝ)
    (s t : Finset (Strands L)) : (kernel L r sign s t).im = 0 := by
  by_cases h : s.card = t.card
  · rw [kernel_gram hL r sign (occupation (project t)) s t
      (h.trans (occupation_project t).symm) (occupation_project t).symm]
    exact Complex.ofReal_im _
  · rw [kernel_off hL r sign s t h, Complex.zero_im]

theorem kernel_symm (hL : 2 ≤ L) (r : ℕ) (sign : (Fin L → Fin 5) → ℝ)
    (s t : Finset (Strands L)) : kernel L r sign s t = kernel L r sign t s := by
  by_cases h : s.card = t.card
  · have ht := (occupation_project t).symm
    have hs := h.trans ht
    rw [kernel_gram hL r sign _ s t hs ht, kernel_gram hL r sign _ t s ht hs]
    apply congrArg Complex.ofReal
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  · rw [kernel_off hL r sign s t h, kernel_off hL r sign t s (Ne.symm h)]

theorem row_ne (hL : 2 ≤ L) (he : Even L) (q : Fin (4*L+1))
    (sign : (Fin L → Fin 5) → ℝ) (hn : ∀ σ, sign σ ≠ 0)
    (s : Finset (Strands L)) (hs : s.card = q.val) :
    row q sign s (lastIndex L q) ≠ 0 := by
  let A := real_block_hermitian L q
  let i := lastIndex L q
  let v : Sector L q → ℝ := fun a => orth A a i
  have hv : v ≠ 0 := by
    intro hz
    have hx := congrArg (fun U => U i i) (orth_left A)
    simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at hx
    have hh (a : Sector L q) : orth A a i = 0 := congrFun hz a
    simp [hh] at hx
  have hvec := orth_eigenvector A i
  rw [real_block_eigenvalues₀] at hvec
  have hnonzero := block_perron_nonzero L hL he q v hv hvec
  have h₁ : occupation (project s) = q := Fin.ext ((occupation_project s).trans hs)
  rw [row, dite_eq_left h₁]
  exact mul_ne_zero (mul_ne_zero (hn _) (normalize_pos _).ne') (hnonzero _)

theorem row_independent (q : Fin (4*L+1)) (sign : (Fin L → Fin 5) → ℝ)
    (hn : ∀ σ, sign σ ≠ 0) (i j : Idx L q) (hij : i ≠ j) :
    ¬ ∃ c : ℝ, ∀ s, s.card = q.val → row q sign s j = c * row q sign s i := by
  rintro ⟨c,hc⟩
  let A := real_block_hermitian L q
  have he (a : Sector L q) : orth A a j = c * orth A a i := by
    obtain ⟨s, hs⟩ := project_surjective a.val
    have h₁ : occupation (project s) = q := hs.symm ▸ a.property
    have hx := hc s ((occupation_project s).symm.trans (congrArg Fin.val h₁))
    have hb : (⟨project s,h₁⟩ : Sector L q) = a := Subtype.ext hs
    rw [row, row, dite_eq_left h₁, dite_eq_left h₁, hb, mul_left_comm c] at hx
    exact mul_left_cancel₀ (mul_ne_zero (hn _) (normalize_pos _).ne') hx
  have hji := congrArg (fun U => U j i) (orth_left A)
  have hjj := congrArg (fun U => U j j) (orth_left A)
  simp only [Matrix.mul_apply, transpose_apply, one_apply, hij.symm, ↓reduceIte] at hji hjj
  have hzero : (∑ a, orth A a j * orth A a j) = 0 := by
    calc
      _ = c * (∑ a, orth A a j * orth A a i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [he a]
        ring
      _ = 0 := by rw [hji, mul_zero]
  exact zero_ne_one (hzero.symm.trans hjj)

end Haldane.Model.Minor
