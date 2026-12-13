import Haldane.Model.StableUnit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Stability under composition

With homogeneous pairs, strict stability survives matching one intermediate
bit. If the mixed coefficient vanished, the diagonal restriction would be
`a + d z²`, with `d ≠ 0` by evaluation at infinity. One of its two roots
lies in the closed upper half-plane. After matching all bits, continuity of
matrix multiplication extends the result to the closure.
-/
noncomputable section
namespace Haldane.Stable
open Complex

private theorem root_upper (v : ℂ) : ∃ z : ℂ, 0 ≤ z.im ∧ z^2 = v := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq v (show 0 < 2 by decide)
  rcases le_total 0 z.im with h | h
  · exact ⟨z, h, hz⟩
  · exact ⟨-z, by simpa, by simpa using hz⟩

private theorem contraction_ne (F : (ℂ × ℂ) → (ℂ × ℂ) → ℂ)
    (hn : ∀ u v, ClosedPair u → ClosedPair v → F u v ≠ 0)
    (hq : ∀ t : ℂ, F (1,t) (1,t) =
      F (1,0) (1,0) + (F (1,0) (0,1) + F (0,1) (1,0))*t + F (0,1) (0,1)*t^2) :
    F (1,0) (0,1) + F (0,1) (1,0) ≠ 0 := by
  intro h
  have hd := hn _ _ ClosedPair.infinity ClosedPair.infinity
  obtain ⟨z, hz, he⟩ := root_upper (-F (1,0) (1,0) / F (0,1) (0,1))
  apply hn _ _ (ClosedPair.one hz) (ClosedPair.one hz)
  rw [hq, h, zero_mul, add_zero, he, mul_div_cancel₀ _ hd, add_neg_cancel]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D E : Matrix (Finset ι) (Finset ι) ℂ}

omit [Fintype ι] in
private theorem update_closed {x : ι → ℂ × ℂ} (hx : ∀ k, ClosedPair (x k))
    (i : ι) {p : ℂ × ℂ} (hp : ClosedPair p) (k : ι) :
    ClosedPair (Function.update x i p k) := by
  by_cases h : k = i
  · subst k; simpa
  · rw [Function.update_of_ne h]
    exact hx k

theorem Strict.mul (hd : Strict D) (he : Strict E) : Strict (D*E) := by
  intro x y hx hy
  have all (A : Finset ι) (z w : ι → ℂ × ℂ) (hz : ∀ k, ClosedPair (z k))
      (hw : ∀ k, ClosedPair (w k)) : partialSymbol D E A x y z w ≠ 0 := by
    induction A using Finset.induction_on generalizing z w with
    | empty =>
      rw [partial_empty]
      exact mul_ne_zero (hd x z hx hz) (he w y hw hy)
    | @insert i s hi ih =>
      rw [partial_insert D E hi]
      exact contraction_ne
        (fun u v => partialSymbol D E s x y (Function.update z i u) (Function.update w i v))
        (fun _ _ hu hv => ih _ _ (update_closed hz i hu) (update_closed hw i hv))
        (partial_quadratic D E hi x y z w)
  rw [← partial_univ D E x y x y]
  exact all _ _ _ hx hy

theorem IsStable.mul (hd : IsStable D) (he : IsStable E) : IsStable (D*E) := by
  let m := fun p : Matrix (Finset ι) (Finset ι) ℂ × Matrix (Finset ι) (Finset ι) ℂ =>
    p.1 * p.2
  have hm : Continuous m := continuous_fst.matrix_mul continuous_snd
  have hp : (D,E) ∈ closure ({M | Strict M} ×ˢ {M | Strict M}) := by
    rw [closure_prod_eq]
    exact ⟨hd,he⟩
  let t := {M : Matrix (Finset ι) (Finset ι) ℂ | Strict M}
  have hs : (t ×ˢ t) ⊆ m ⁻¹' closure t := by
    rintro ⟨X,Y⟩ ⟨hX,hY⟩
    show X*Y ∈ closure t
    exact subset_closure (show Strict (X*Y) from Strict.mul hX hY)
  exact (closure_minimal hs (isClosed_closure.preimage hm)) hp

theorem IsStable.pow (hd : IsStable D) (n : ℕ) : IsStable (D^n) := by
  induction n with
  | zero => rw [pow_zero]; exact stable_one _
  | succ n ih => rw [pow_succ]; exact ih.mul hd

end Haldane.Stable
