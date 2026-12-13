import Haldane.Model.StableGates
import Haldane.Model.StableProduct
import Haldane.Model.StableBlur

/-!
# Matrix symbols for the two local operations

A state of two strands is a subset of Bool. In the singleton sector the
unnormalized singlet C is the two-by-two all-ones matrix. In each of the
other two sectors it vanishes.
-/
noncomputable section
namespace Haldane.Stable
open Matrix NormedSpace

abbrev PairMatrix (R : Type*) := Matrix (Finset Bool) (Finset Bool) R

def singlet : PairMatrix ℝ :=
  of fun S T => if S.card = 1 ∧ T.card = 1 then 1 else 0

def averaging : PairMatrix ℝ :=
  of fun S T => if S.card = 1 ∧ T.card = 1 then 1/2 else if S = T then 1 else 0

def heat (t : ℝ) : PairMatrix ℝ :=
  exp ((-t) • ((1/4:ℝ) • (1 : PairMatrix ℝ) - (1/2:ℝ) • singlet))

private theorem four_states {R : Type*} [AddCommMonoid R] (f : Finset Bool → R) :
    ∑ S, f S = f ∅ + (f {false} + (f {true} + f {false,true})) := by
  rw [show (Finset.univ : Finset (Finset Bool)) = {∅, {false}, {true}, {false,true}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

theorem singlet_square : singlet * singlet = (2:ℝ) • singlet := by
  ext S T
  rw [Matrix.mul_apply, four_states]
  by_cases hS : S.card = 1 <;> by_cases hT : T.card = 1 <;>
    norm_num [singlet, hS, hT]

theorem heat_eq (t : ℝ) :
    heat t = Real.exp (-t/4) • (1 + ((Real.exp t - 1)/2) • singlet) :=
  signed_gate_exp singlet singlet_square t

def chart (p z : Bool → ℂ) (i : Bool) : ℂ × ℂ := (p i, p i * z i)

theorem heat_chart (p q x y : Bool → ℂ) (t : ℝ) :
    symbol ((heat t).map (↑)) (chart p x) (chart q y) =
      Real.exp (-t/4) * p false * p true * q false * q true *
        ((x false + y false) * (x true + y true) +
         (((Real.exp t - 1)/2 : ℝ) : ℂ) * (x false + x true) * (y false + y true)) := by
  rw [heat_eq]
  simp only [symbol, four_states, mon, Fintype.prod_bool, chart]
  simp +decide [singlet]
  ring

theorem average_chart (p q x y : Bool → ℂ) :
    symbol (averaging.map (↑)) (chart p x) (chart q y) =
      p false * p true * q false * q true *
        (((x false + y false) * (x true + y true) +
          (x false + y true) * (x true + y false))/2) := by
  simp only [symbol, four_states, mon, Fintype.prod_bool, chart]
  simp +decide [averaging]
  ring

private def affine (p : Bool → ℂ × ℂ) (i : Bool) : ℂ := (p i).2 / (p i).1

private theorem expand_chart (p : Bool → ℂ × ℂ) (hp : ∀ i, (p i).1 ≠ 0) :
    chart (fun i => (p i).1) (affine p) = p := by
  funext i
  simp [chart, affine, mul_div_cancel₀ _ (hp i)]

theorem heat_symbol_of_im_div {t : ℝ} (ht : 0 ≤ t)
    (x y : Bool → ℂ × ℂ) (hx : ∀ i, (x i).1 ≠ 0) (hy : ∀ i, (y i).1 ≠ 0)
    (hxd : ∀ i, 0 < ((x i).2/(x i).1).im) (hyd : ∀ i, 0 < ((y i).2/(y i).1).im) :
    symbol ((heat t).map (↑)) x y ≠ 0 := by
  have hc : 0 ≤ (Real.exp t - 1) / 2 :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp ht)) (by norm_num)
  rw [← expand_chart x hx, ← expand_chart y hy, heat_chart]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hx false))
    (hx true)) (hy false)) (hy true))
    (heat_gate_ne_zero (hxd false) (hxd true) (hyd false) (hyd true) hc)

theorem average_symbol_of_im_div (x y : Bool → ℂ × ℂ)
    (hx : ∀ i, (x i).1 ≠ 0) (hy : ∀ i, (y i).1 ≠ 0)
    (hxd : ∀ i, 0 < ((x i).2/(x i).1).im) (hyd : ∀ i, 0 < ((y i).2/(y i).1).im) :
    symbol (averaging.map (↑)) x y ≠ 0 := by
  rw [← expand_chart x hx, ← expand_chart y hy, average_chart]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hx false) (hx true)) (hy false)) (hy true))
    (average_gate_ne_zero (hxd false) (hxd true) (hyd false) (hyd true))

theorem heat_symbol_ne_zero {t : ℝ} (ht : 0 ≤ t) (x y : Bool → ℂ × ℂ)
    (hx : ∀ i, Interior (x i)) (hy : ∀ i, Interior (y i)) :
    symbol ((heat t).map (↑)) x y ≠ 0 :=
  heat_symbol_of_im_div ht x y (fun i => (hx i).fst_ne) (fun i => (hy i).fst_ne)
    (fun i => (hx i).im_div) (fun i => (hy i).im_div)

theorem average_symbol_ne_zero (x y : Bool → ℂ × ℂ)
    (hx : ∀ i, Interior (x i)) (hy : ∀ i, Interior (y i)) :
    symbol (averaging.map (↑)) x y ≠ 0 :=
  average_symbol_of_im_div x y (fun i => (hx i).fst_ne) (fun i => (hy i).fst_ne)
    (fun i => (hx i).im_div) (fun i => (hy i).im_div)

theorem heat_stable {t : ℝ} (ht : 0 ≤ t) : IsStable ((heat t).map (↑)) :=
  stable_of_interior _ (heat_symbol_ne_zero ht)

theorem average_stable : IsStable (averaging.map (↑)) :=
  stable_of_interior _ average_symbol_ne_zero

/-- Exchange two coordinates with probability k/(1+k). -/
def swapStep {ι : Type*} [DecidableEq ι] (a b : ι) (k : ℕ) :
    Matrix (Finset ι) (Finset ι) ℂ :=
  of fun s t => ((if s = t then 1 else 0) +
    (k:ℂ) * (if (Equiv.swap a b).finsetCongr s = t then 1 else 0)) / (1+k)

def project4 : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ :=
  of fun s t => if s.card = t.card then (Nat.choose 4 s.card : ℂ)⁻¹ else 0

theorem swap_chart (p q x y : Bool → ℂ) (k : ℕ) :
    symbol (swapStep false true k) (chart p x) (chart q y) =
      p false * p true * q false * q true *
        ((x false + y false) * (x true + y true) +
          (k:ℂ) * (x false + y true) * (x true + y false)) / (1+k) := by
  simp only [symbol, four_states, mon, Fintype.prod_bool, chart]
  simp +decide [swapStep, -Equiv.finsetCongr_apply]
  ring

theorem swap_symbol_ne_zero (k : ℕ) (x y : Bool → ℂ × ℂ)
    (hx : ∀ i, Interior (x i)) (hy : ∀ i, Interior (y i)) :
    symbol (swapStep false true k) x y ≠ 0 := by
  have h₁ (i) := (hx i).fst_ne
  have h₂ (i) := (hy i).fst_ne
  rw [← expand_chart x h₁, ← expand_chart y h₂, swap_chart]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (h₁ false) (h₁ true)) (h₂ false)) (h₂ true)) ?_) ?_
  · have h := quadratic_ne_zero
      (a := affine x false + affine y false) (b := affine x true + affine y true)
      (d := affine x false + affine y true) (e := affine x true + affine y false)
      (add_pos (hx false).im_div (hy false).im_div)
      (add_pos (hx true).im_div (hy true).im_div)
      (add_pos (hx false).im_div (hy true).im_div)
      (add_pos (hx true).im_div (hy false).im_div) (by ring) (Nat.cast_nonneg k)
    simpa using h
  · exact_mod_cast (by omega : 1 + k ≠ 0)

theorem swap_stable (k : ℕ) : IsStable (swapStep false true k) :=
  stable_of_interior _ (swap_symbol_ne_zero k)

end Haldane.Stable
