import SpinPurityResult
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Power sums of the spatial spectrum at a wider ring. The size-biased
law places weight p_i at value p_i. Its mean is the purity. A tangent
line at the comparison tail value bounds every contribution. At the
largest weight we also retain the convex remainder. -/

namespace SpinTwo.Purity

open Real Finset Set

private theorem power_secant {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hs : 1 ≤ s) :
    s*a^(s-1)*(b-a) ≤ b^s-a^s ∧ b^s-a^s ≤ s*b^(s-1)*(b-a) := by
  let f : ℝ → ℝ := fun x => x^s
  have hder (x : ℝ) : HasDerivAt f (s*x^(s-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hs)
  have hall : Differentiable ℝ f := fun x => (hder x).differentiableAt
  obtain ⟨u,hu,slope⟩ := exists_deriv_eq_slope f hab
    hall.continuous.continuousOn hall.differentiableOn
  rw [(hder u).deriv] at slope
  change s*u^(s-1) = (b^s-a^s)/(b-a) at slope
  have diff : 0 < b-a := sub_pos.mpr hab
  have eq := (eq_div_iff diff.ne').mp slope
  have low := rpow_le_rpow ha hu.1.le (sub_nonneg.mpr hs)
  have high := rpow_le_rpow (ha.trans hu.1.le) hu.2.le (sub_nonneg.mpr hs)
  constructor
  · rw [← eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low (by linarith)) diff.le
  · rw [← eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high (by linarith)) diff.le

/-- The abstract lower bound needs a tail cap relative to the total
tail mass. A threefold largest tail weight implies that cap. -/
theorem head_of_purity {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (g : ι) {c : ℝ}
    (nn : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (top : ∀ i, p i ≤ p g)
    (cap : ∀ i, i ≠ g → 3*p i ≤ 1-p g)
    (branch : 1 < 4*c) (high : c^2+(1-c)^2/3 ≤ ∑ i, p i^2) :
    c ≤ p g := by
  have tail : ∑ i ∈ univ.erase g, p i = 1-p g := by
    rw [eq_sub_iff_add_eq, sum_erase_add _ p (mem_univ _), norm]
  have bound : ∑ i, p i^2 ≤ (p g)^2+(1-p g)^2/3 := by
    rw [← sum_erase_add _ (fun i => p i^2) (mem_univ g), add_comm]
    calc
      _ ≤ (p g)^2+((1-p g)/3)*∑ i ∈ univ.erase g, p i := by
        rw [mul_sum]
        apply add_le_add le_rfl
        apply sum_le_sum
        intro i hi
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith [cap i (mem_erase.mp hi).1]) (nn i)
      _ = _ := by rw [tail]; ring
  have mass : ∑ i, p i^2 ≤ p g := by
    calc
      _ ≤ ∑ i, p g*p i := sum_le_sum fun i _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (top i) (nn i)
      _ = _ := by rw [← mul_sum, norm, mul_one]
  have pg : 1 < 4*p g := by
    have sqgap : 0 < (4*c-1)^2 := sq_pos_of_pos (by linarith)
    linarith only [sqgap, high, mass]
  by_contra! bad
  have strict : 0 < (c-p g)*(4*(c+p g)-2) := mul_pos (by linarith) (by linarith)
  linarith only [strict, bound, high]

/-- If the purity exceeds the benchmark, the higher power sum exceeds
that of one head of mass c and three equal tails of mass y. -/
theorem higher_moment {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (g : ι) {c y s : ℝ}
    (nn : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (top : ∀ i, p i ≤ p g) (cap : ∀ i, i ≠ g → 3*p i ≤ 1-p g)
    (branch : 1 < 4*c) (hy : 0 ≤ y) (total : c+3*y = 1)
    (high : c^2+3*y^2 ≤ ∑ i, p i^2) (hs : 1 ≤ s) :
    c^(s+1)+3*y^(s+1) ≤ ∑ i, p i^(s+1) := by
  have cy : y ≤ c := by linarith
  have hc : 0 ≤ c := by linarith
  have head : c ≤ p g := head_of_purity p g nn norm top cap branch (by
    have eq : c^2+(1-c)^2/3 = c^2+3*y^2 := by rw [show 1-c = 3*y by linarith]; ring
    rwa [eq])
  let d := s*y^(s-1)
  let f := fun z : ℝ => z^s-y^s-d*(z-y)
  have dnn : 0 ≤ d := by dsimp [d]; exact mul_nonneg (by linarith) (rpow_nonneg hy _)
  have rem (z : ℝ) (hz : 0 ≤ z) : 0 ≤ f z := by
    rcases lt_trichotomy z y with small | eq | large
    · have b := (power_secant hz small hs).2
      dsimp [f,d]
      linarith only [b]
    · rw [eq]
      dsimp [f]
      ring_nf
      exact le_rfl
    · exact sub_nonneg.mpr (power_secant hy large hs).1
  have cmp : f c ≤ f (p g) := by
    rcases eq_or_lt_of_le head with eq | lt
    · rw [eq]
    have coef : d ≤ s*c^(s-1) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hy cy (by linarith)) (by linarith)
    have b := (mul_le_mul_of_nonneg_right coef (sub_nonneg.mpr head)).trans
      (power_secant hc lt hs).1
    dsimp [f]
    linarith only [b]
  have strong : c*f c ≤ ∑ i, p i*f (p i) := by
    calc
      _ ≤ p g*f (p g) := mul_le_mul head cmp (rem _ hc) (nn g)
      _ ≤ _ := single_le_sum (fun i _ => mul_nonneg (nn i) (rem _ (nn i))) (mem_univ g)
  have power (z : ℝ) (hz : 0 ≤ z) : z^(s+1) = z*z^s := by
    rcases eq_or_lt_of_le hz with h | h
    · have hp : 0 < s+1 := by linarith
      simp [← h, Real.zero_rpow hp.ne']
    · rw [Real.rpow_add h, Real.rpow_one, mul_comm]
  have sum_form : ∑ i, p i^(s+1) =
      ∑ i, p i*f (p i) + y^s + d*((∑ i, p i^2)-y) := by
    calc
      _ = ∑ i, (p i*f (p i) + p i*y^s + d*(p i^2-p i*y)) := by
        apply sum_congr rfl
        intro i _
        rw [power _ (nn i)]
        dsimp [f]
        ring
      _ = _ := by simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, norm, one_mul]
  have lower : c^(s+1)+3*y^(s+1) =
      c*f c + y^s + d*(c^2+3*y^2-y) := by
    rw [power _ hc, power _ hy]
    dsimp [f]
    linear_combination (y^s-d*y)*(total)
  rw [lower,sum_form]
  linarith only [strong,mul_le_mul_of_nonneg_left (sub_le_sub_right high y) dnn]

private noncomputable def pairPower (a j : ℝ) := (1-3*a)^j+3*a^j

private theorem pairPower_anti {a b j : ℝ} (ha : 0 ≤ a) (ab : a ≤ b)
    (hb : b ≤ 1/4) (hj : 1 ≤ j) : pairPower b j ≤ pairPower a j := by
  rcases eq_or_lt_of_le ab with h | h
  · rw [h]
  have nn : 0 ≤ 1-3*b := by linarith
  have first := (power_secant nn (show 1-3*b < 1-3*a by linarith) hj).1
  have second := (power_secant ha h hj).2
  have diff := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (ha.trans ab) (show b ≤ 1-3*b by linarith)
        (sub_nonneg.mpr hj)) (show 0 ≤ j by linarith))
    (sub_nonneg.mpr ab)
  unfold pairPower
  linarith only [first,second,diff]

private theorem power_aspect {x j : ℝ} (hx : 0 ≤ x) :
    (x^2)^j = x^(2*j) := by
  rw [show x^2 = x^(2:ℝ) by norm_cast, ← rpow_mul hx]

/-- The comparison survives normalization by the actual purity. This
is the power of the squared probability list used in a spatial crossing. -/
theorem normalized_moment {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (g : ι) {c₀ y₀ j : ℝ} (hj : 1 ≤ j)
    (nn : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (top : ∀ i, p i ≤ p g) (cap : ∀ i, i ≠ g → 3*p i ≤ 1-p g)
    (branch : 1 < 4*c₀) (hy₀ : 0 ≤ y₀) (total : c₀+3*y₀ = 1)
    (high : c₀^2+3*y₀^2 ≤ ∑ i, p i^2) :
    (c₀^(2*j)+3*y₀^(2*j))/(c₀^2+3*y₀^2)^j ≤
      (∑ i, p i^(2*j))/(∑ i, p i^2)^j := by
  let M := ∑ i, p i^2
  let m := c₀^2+3*y₀^2
  change m ≤ M at high
  have hc₀ : 0 < c₀ := by linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have hM := hm.trans_le high
  have bound : M ≤ 1 := by
    have pg : p g ≤ 1 := by rw [← norm]; exact single_le_sum (fun i _ => nn i) (mem_univ g)
    calc
      _ ≤ ∑ i, p i := sum_le_sum fun i _ => by
        rw [sq]
        exact (mul_le_mul_of_nonneg_right ((top i).trans pg) (nn i)).trans_eq (one_mul _)
      _ = 1 := norm
  have below : 0 < 3*(4*M-1) := by
    have h : 0 < (4*c₀-1)^2 := sq_pos_of_pos (by linarith)
    dsimp [m] at high
    nlinarith only [h,high,total,
      show c₀^2+3*y₀^2 = (1+(4*c₀-1)^2/3)/4 by
        rw [show y₀ = (1-c₀)/3 by linarith]; ring]
  let d := Real.sqrt (3*(4*M-1))
  have hdn : 0 ≤ d := sqrt_nonneg _
  have hds : d^2 = 3*(4*M-1) := sq_sqrt below.le
  let c := (1+d)/4
  let y := (1-c)/3
  have cym : c^2+3*y^2 = M := by dsimp [y,c]; nlinarith only [hds]
  have hb : 1 < 4*c := by dsimp [c,d]; linarith only [sqrt_pos.2 below]
  have c1 : c ≤ 1 := by
    have d3 : d ≤ 3 := by
      by_contra! gt
      nlinarith only [hds,bound,mul_pos (show 0 < d-3 by linarith) (show 0 < d+3 by linarith)]
    dsimp [c]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have c_ge : c₀ ≤ c := by
    by_contra! bad
    have diff := mul_pos (show 0 < c₀-c by linarith) (show 0 < 4*(c+c₀)-2 by linarith)
    dsimp [m] at high
    have ys : y=(1-c)/3 := rfl
    nlinarith only [diff,high,cym,
      show c^2+3*y^2 = c^2+(1-c)^2/3 by rw [ys]; ring,
      show c₀^2+3*y₀^2 = c₀^2+(1-c₀)^2/3 by rw [show y₀=(1-c₀)/3 by linarith]; ring]
  have y_le : y ≤ y₀ := by dsimp [y]; linarith
  have cross : y^2/M ≤ y₀^2/m :=
    (div_le_div_iff₀ hM hm).mpr
      (calc
        y^2*m ≤ y₀^2*m := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy y_le _) hm.le
        _ ≤ y₀^2*M := mul_le_mul_of_nonneg_left high (sq_nonneg _))
  have right : y₀^2/m ≤ 1/4 := (div_le_iff₀ hm).mpr (by
    dsimp [m]
    have yc : y₀ ≤ c₀ := by linarith
    nlinarith only [pow_le_pow_left₀ hy₀ yc 2])
  have pair {x z A : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hA : 0 < A)
      (eq : x^2+3*z^2 = A) :
      pairPower (z^2/A) j = (x^(2*j)+3*z^(2*j))/A^j := by
    unfold pairPower
    rw [show 1-3*(z^2/A) = x^2/A by field_simp; linarith,
      div_rpow (sq_nonneg x) hA.le, div_rpow (sq_nonneg z) hA.le,
      power_aspect hx, power_aspect hz]
    ring
  have cmp := pairPower_anti (show 0 ≤ y^2/M by positivity) cross right hj
  rw [pair hc₀.le hy₀ hm rfl, pair (show 0 ≤ c by linarith) hy hM cym] at cmp
  apply cmp.trans
  have fit := higher_moment p g nn norm top cap hb hy (by dsimp [y]; ring) cym.le
      (s := 2*j-1) (by linarith)
  rw [sub_add_cancel] at fit
  exact div_le_div_of_nonneg_right fit (rpow_nonneg hM.le j)

section Width

variable {ι : Type} [Fintype ι]

private theorem pow_aspect {r j : ℝ} (hr : 0 ≤ r) {w L : ℕ}
    (aspect : (w:ℝ)*j = L) : (r^w)^j = r^L := by
  rw [← rpow_natCast r w, ← rpow_mul hr, aspect, rpow_natCast]

private theorem normalized_power_sum (r : ι → ℝ) (nn : ∀ i, 0 ≤ r i)
    {w L : ℕ} {j : ℝ} (aspect : (w:ℝ)*j = L) :
    ∑ i, (r i^w/(∑ k, r k^w))^j = (∑ i, r i^L)/(∑ k, r k^w)^j := by
  have nnSum : 0 ≤ ∑ k, r k^w := sum_nonneg fun i _ => pow_nonneg (nn i) _
  calc
    _ = ∑ i, r i^L/(∑ k, r k^w)^j := by
      apply sum_congr rfl
      intro i _
      rw [div_rpow (pow_nonneg (nn i) _) nnSum, pow_aspect (nn i) aspect]
    _ = _ := (sum_div _ _ _).symm

/-- The numerator ratio grows from the normalized squared spatial law. -/
theorem numerator_of_list [DecidableEq ι] (r : ι → ℝ) (g : ι) (nn : ∀ i, 0 ≤ r i)
    (top : ∀ i, r i ≤ r g) {w L : ℕ} {j q : ℝ}
    (hj : 1 ≤ j) (hq : 0 < q) (hs : q < 3)
    (aspect : (w:ℝ)*(2*j) = L)
    (pos : 0 < ∑ i, r i^w)
    (cap : ∀ i, i ≠ g → 3*r i^w ≤ (∑ k, r k^w)-r g^w)
    (ready : Tail.P q ≤ (∑ i, r i^(2*w))/(∑ i, r i^w)^2) :
    Tail.crossed q (j-1)/(Tail.P q)^j ≤ (∑ i, r i^L)/(∑ i, r i^(2*w))^j := by
  let A := ∑ i, r i^w
  let B := ∑ i, r i^(2*w)
  let D := ∑ i, r i^L
  let c := 1/(1+q)
  let y := (q/3)/(1+q)
  let p := fun i => r i^w/A
  have hq1 : 0 < 1+q := by linarith
  have bnorm : Tail.P q = c^2+3*y^2 := by
    unfold Tail.P c y
    field_simp
  have cpos : 0 < Tail.P q := by unfold Tail.P; positivity
  have Bpos : 0 < B := by
    have h := cpos.trans_le ready
    exact (div_pos_iff.mp h).elim And.left (fun k => (not_lt_of_ge (sq_nonneg _) k.2).elim)
  have pp : ∀ i, 0 ≤ p i := fun i => div_nonneg (pow_nonneg (nn i) _) pos.le
  have tot : ∑ i, p i = 1 := by unfold p; rw [← sum_div, div_self pos.ne']
  have big : ∀ i, p i ≤ p g := fun i =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (nn i) (top i) _) pos.le
  have small (i : ι) (hi : i ≠ g) : 3*p i ≤ 1-p g := by
    unfold p
    calc
      _ = (3*r i^w)/A := by ring
      _ ≤ (A-r g^w)/A := div_le_div_of_nonneg_right (cap i hi) pos.le
      _ = _ := by rw [sub_div, div_self pos.ne']
  have branch : 1 < 4*c := by
    unfold c
    rw [mul_one_div]
    exact (lt_div_iff₀ hq1).mpr (by linarith)
  have total : c+3*y = 1 := by dsimp [c,y]; field_simp
  have square : ∑ i, p i^2 = B/A^2 := by
    simpa only [rpow_natCast] using
      (normalized_power_sum r nn (w := w) (L := 2*w) (j := ((2:ℕ):ℝ))
        (by push_cast; ring))
  have upper : c^2+3*y^2 ≤ ∑ i, p i^2 := by
    rw [← bnorm,square]
    exact ready
  have h := normalized_moment p g hj pp tot big small branch
      (show 0 ≤ y by dsimp [y]; positivity) total upper
  have qeq : c^(2*j)+3*y^(2*j) = Tail.crossed q (j-1) := by
    rw [Tail.crossed_eq hq, show 1+(j-1) = j by ring]
    dsimp [c,y]
    rw [div_rpow zero_le_one hq1.le, div_rpow (by positivity) hq1.le, one_rpow]
    ring
  have powered : ∑ i, p i^(2*j) = D/A^(2*j) := normalized_power_sum r nn aspect
  rw [qeq, ← bnorm, square, powered, div_rpow Bpos.le (sq_nonneg A), power_aspect pos.le] at h
  have clean : (D/A^(2*j))/(B^j/A^(2*j)) = D/B^j := by
    have Ap : A^(2*j) ≠ 0 := (rpow_pos_of_pos pos _).ne'
    have Bp : B^j ≠ 0 := (rpow_pos_of_pos Bpos _).ne'
    field_simp
  rwa [clean] at h

/-- At fixed inverse temperature, the spatial power norm yields the
upper bound on the thermal denominator at the larger even length. -/
theorem denominator_of_list (r : ι → ℝ) (nn : ∀ i, 0 ≤ r i)
    {n L : ℕ} {j : ℝ} (hj : 1 ≤ j) (aspect : (n:ℝ)*j = L)
    (pos : 0 < ∑ i, r i^n) :
    (∑ i, r i^L) ≤ (∑ i, r i^n)^j := by
  let A := ∑ i, r i^n
  let p := fun i => r i^n/A
  have h (i : ι) : 0 ≤ p i ∧ p i ≤ 1 := by
    refine ⟨div_nonneg (pow_nonneg (nn i) _) pos.le,?_⟩
    exact (div_le_one₀ pos).mpr (single_le_sum (fun k _ => pow_nonneg (nn k) _) (mem_univ i))
  have s : ∑ i, p i = 1 := by unfold p; rw [← sum_div, div_self pos.ne']
  have b : ∑ i, p i^j ≤ 1 := by
    calc
      _ ≤ ∑ i, p i := sum_le_sum fun i _ => by
        nth_rw 2 [← rpow_one (p i)]
        exact rpow_le_rpow_of_exponent_ge' (h i).1 (h i).2 zero_le_one hj
      _ = _ := s
  rw [show (∑ i, p i^j) = (∑ i, r i^L)/A^j from normalized_power_sum r nn aspect] at b
  exact (div_le_one₀ (rpow_pos_of_pos pos _)).mp b

/-- Combining the two partitions gives the thermal purity after
increasing only the width. The statement needs moments only at
w, 2w and the target length, so its target may be 2 mod 4. -/
theorem crossing_algebra {U V B D q j : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hB : 0 < B) (hD : 0 ≤ D)
    (hq : 0 < q) (hj : 1 ≤ j)
    (therm : Tail.P q ≤ B/U^2) (denom : V ≤ U^j)
    (num : Tail.crossed q (j-1)/(Tail.P q)^j ≤ D/B^j) :
    Tail.crossed q (j-1) ≤ D/V^2 := by
  have hP : 0 < Tail.P q := by unfold Tail.P; positivity
  have pc := rpow_le_rpow hP.le therm (by linarith : 0 ≤ j)
  have C : 0 < (Tail.P q)^j := rpow_pos_of_pos hP _
  have V2 : 0 < V^2 := sq_pos_of_pos hV
  have norm : 0 < (U^j)^2 := sq_pos_of_pos (rpow_pos_of_pos hU _)
  calc
    _ ≤ (Tail.P q)^j*(D/B^j) := by
      have b := (div_le_iff₀ C).mp num
      simpa only [mul_comm (D/B^j)] using b
    _ ≤ (B/U^2)^j*(D/B^j) := mul_le_mul_of_nonneg_right pc (by positivity)
    _ = D/(U^j)^2 := by
      have power : (U^2)^j = (U^j)^2 := by
        rw [power_aspect hU.le, ← rpow_natCast (U^j) 2, ← rpow_mul hU.le]
        push_cast
        rw [mul_comm (2:ℝ) j]
      rw [div_rpow hB.le (sq_nonneg _), power]
      have pb : B^j ≠ 0 := (rpow_pos_of_pos hB _).ne'
      have pu : (U^j)^2 ≠ 0 := norm.ne'
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hD V2 (pow_le_pow_left₀ hV.le denom 2)

end Width

end SpinTwo.Purity

#print axioms SpinTwo.Purity.head_of_purity
#print axioms SpinTwo.Purity.higher_moment
#print axioms SpinTwo.Purity.normalized_moment
#print axioms SpinTwo.Purity.numerator_of_list
#print axioms SpinTwo.Purity.denominator_of_list
#print axioms SpinTwo.Purity.crossing_algebra
