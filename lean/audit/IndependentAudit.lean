import SpinTwoRing

/-!
Additional interface audit for the magnetic-basis statement.
We define the exchange entries without a bond embedding or Kronecker product,
index all energies by their finite ranks, and put exact fractions in the inputs.
-/

noncomputable section
open Matrix NormedSpace
open scoped Kronecker
namespace IndependentAudit

abbrev Config (n : ℕ) := Fin n → Fin 5

def m (a : Fin 5) : ℝ := a.val - (2 : ℝ)

def z (a b : Fin 5) : ℂ := if a = b then (m b : ℂ) else 0

def up (a b : Fin 5) : ℂ :=
  if a.val = b.val + 1 then (Real.sqrt (6 - m b * (m b + 1)) : ℂ) else 0

def nextSite {n : ℕ} (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ j.pos⟩

def exchangeEntry (a b c d : Fin 5) : ℂ :=
  z a c * z b d + (up a c * star (up d b) + star (up c a) * up b d) / 2

def matrix (J : ℝ) (n : ℕ) : Matrix (Config n) (Config n) ℂ := Matrix.of fun σ τ =>
  (J : ℂ) * ∑ i : Fin n,
    if ∀ k, k ≠ i → k ≠ nextSite i → σ k = τ k then
      exchangeEntry (σ i) (σ (nextSite i)) (τ i) (τ (nextSite i))
    else 0

theorem z_entry (a b : Fin 5) : z a b = SpinTwoRing.Sz a b := by
  fin_cases a <;> fin_cases b <;> norm_num [z, m, SpinTwoRing.Sz, Matrix.diagonal_apply]

theorem up_entry (a b : Fin 5) : up a b = SpinTwoRing.Sp a b := by
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  fin_cases a <;> fin_cases b <;> norm_num [up, m, SpinTwoRing.Sp, s4]

theorem ring_entry (J : ℝ) (n : ℕ) : matrix J n = SpinTwoRing.H J n := by
  have hn (i : Fin n) : nextSite i = finRotate n i :=
    Fin.ext (CertifiedGaps.val_finRotate_eq_mod i).symm
  ext σ τ
  simp only [matrix, of_apply, hn, SpinTwoRing.H, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, CertifiedGaps.bondOp, SpinTwoRing.bond, Matrix.add_apply,
    kroneckerMap_apply, conjTranspose_apply, exchangeEntry, z_entry, up_entry]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> ring

theorem herm (J : ℝ) (n : ℕ) : (matrix J n).IsHermitian := by
  rw [ring_entry]
  exact SpinTwoRing.hermitian J n

abbrev Rank (n : ℕ) := Fin (Fintype.card (Config n))

def energy (J : ℝ) (n : ℕ) (i : Rank n) : ℝ :=
  (herm J n).eigenvalues₀ i.rev

def k : ℝ := 476124821542906 / 100000000000000

def shiftedGround (n : ℕ) : ℝ :=
  energy 1 n ⟨0, Fintype.card_pos⟩ + n * k

def partition (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Config n, Real.exp (-(t * ((herm 1 n).eigenvalues i + n * k)))

theorem k_eq : k = SpinTwoRing.K := by
  norm_num [k, SpinTwoRing.K]

theorem card_full (n : ℕ) : Fintype.card (Config n) = 5^n := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem rank_count (n : ℕ) (J e : ℝ) :
    (Finset.univ.filter (fun i : Rank n => energy J n i = e)).card =
      Module.finrank ℂ (Module.End.eigenspace (matrix J n).toEuclideanLin (e : ℂ)) := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (herm J n)
  rw [← hs.card_filter_eigenvalues_eq finrank_euclideanSpace]
  refine Finset.card_equiv Fin.revPerm fun i => ?_
  rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    and_iff_right (Finset.mem_univ _)]
  exact Complex.ofReal_inj.symm

theorem sorted (n : ℕ) (J : ℝ) : Monotone (energy J n) :=
  fun _ _ hij => (herm J n).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

private theorem same_list {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (e : A = B) : ha.eigenvalues₀ = hb.eigenvalues₀ := by
  subst B
  rfl

theorem in_range (J : ℝ) (n : ℕ) (i : Rank n) :
    energy J n i = SpinTwoRing.E J n i.val := by
  rw [energy, SpinTwoRing.E, dite_eq_left i.isLt,
    same_list (herm J n) (SpinTwoRing.hermitian J n) (ring_entry J n)]

theorem x_eq (n : ℕ) : shiftedGround n = SpinTwoRing.x n := by
  rw [shiftedGround, in_range, SpinTwoRing.x, k_eq]

theorem partition_eq (n : ℕ) (t : ℝ) : partition n t = SpinTwoRing.F n t := by
  have hs : (herm 1 n).eigenvalues = (SpinTwoRing.hermitian 1 n).eigenvalues :=
    CertifiedGaps.IsHermitian.eigenvalues_eq_of_eq _ _ (ring_entry 1 n)
  have separate : SpinTwoRing.F n t =
      Real.exp (-t * (n * SpinTwoRing.K)) * CertifiedGaps.gibbsTrace (SpinTwoRing.H 1 n) t := by
    rw [SpinTwoRing.F, CertifiedGaps.gibbsTrace, smul_add, smul_smul,
      Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
      CertifiedGaps.exp_smul_one, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
    rw [show -(t:ℂ) * (n * SpinTwoRing.K) = ((-t * (n * SpinTwoRing.K) : ℝ) : ℂ)
      by push_cast; rfl, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  rw [partition, hs, k_eq, separate, CertifiedGaps.gibbsTrace_eq_sum (SpinTwoRing.hermitian 1 n),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem usable (n : ℕ) (h : 4 ≤ n) : 1 < Fintype.card (Config n) := by
  rw [card_full]
  exact lt_of_lt_of_le (by decide : 1 < 5^4) (Nat.pow_le_pow_right (by decide) h)


/-! The following arguments precede any use of the four inequalities. -/

open Haldane Haldane.Model

private theorem unit_level {n : ℕ} (hn : RingSize n) (i : Rank n) :
    energy 1 n i = levels model n i.val := by
  have h : matrix 1 n = magneticHamiltonian n := by
    rw [ring_entry, SpinTwoRing.H, Complex.ofReal_one, one_smul]
    rfl
  have e : (herm 1 n).eigenvalues = model.spectrum n :=
    (CertifiedGaps.IsHermitian.eigenvalues_eq_of_eq _ (magneticHamiltonian_isHermitian n) h).trans
      (magnetic_spectrum (by have := hn.1; omega))
  have hi : i.val < 5^n := (card_full n) ▸ i.isLt
  rw [levels_eq model hi, ← e]
  simp only [Matrix.IsHermitian.eigenvalues, levelIndex, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

/-- Every actual excited rank at unit exchange is at least 2/n above the ground. -/
theorem fixed_floor {n : ℕ} (hn : 4 ≤ n) (he : Even n) (i : Rank n) (hi : i.val ≠ 0) :
    2/(n : ℝ) ≤ energy 1 n i - energy 1 n ⟨0, Fintype.card_pos⟩ := by
  have h : RingSize n := ⟨hn,he⟩
  rw [unit_level h, unit_level h]
  have hd : i.val < 5^n := (card_full n) ▸ i.isLt
  have hf := physical_order.floor h
  rw [mul_one] at hf
  exact hf.trans (sub_le_sub (physical_order.leastExcited h
    (Nat.one_le_iff_ne_zero.mpr hi) hd) le_rfl)

private abbrev d := SpinTwo.data 1 (levels model)

private theorem density_formula {n : ℕ} (hn : RingSize n) :
    shiftedGround n = -d.a n := by
  rw [shiftedGround, unit_level hn, k_eq]
  change levels model n 0 + n * SpinTwo.K = -(-(levels model n 0 / 1) - n * SpinTwo.K)
  ring

private theorem trace_upper (n : ℕ) {t : ℝ} (ht : 0 < t) :
    d.F n t ≤ (5:ℝ)^n * Real.exp (t * d.a n) := by
  change (∑ i ∈ Finset.range (5^n), Real.exp (-t * (levels model n i / 1 + n * SpinTwo.K))) ≤ _
  calc
    _ ≤ ∑ _i ∈ Finset.range (5^n), Real.exp (t * d.a n) := by
      refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr ?_
      have hm := levels_mono model (Nat.zero_le i) (Finset.mem_range.mp hi)
      change -t * _ ≤ t * (-(levels model n 0 / 1) - n * SpinTwo.K)
      rw [div_one, div_one]
      nlinarith only [mul_le_mul_of_nonneg_left hm ht.le]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl

/-- The comparison at all positive times implies the inequality for ground
energy densities. A single large finite time suffices to refute a violation. -/
theorem density_mono {n l : ℕ} (hn : 4 ≤ n) (en : Even n) (hl : 4 ≤ l) (el : Even l)
    (hnl : n ≤ l) : shiftedGround n / n ≤ shiftedGround l / l := by
  have sn : RingSize n := ⟨hn,en⟩
  have sl : RingSize l := ⟨hl,el⟩
  obtain ⟨space⟩ := space_trace
  have axes := (SpinTwo.spectra (by norm_num : (0:ℝ) < 1) physical_order space).axes
  let j : ℝ := l / (n:ℝ)
  have hj : 1 ≤ j := (one_le_div sn.pos).mpr (by exact_mod_cast hnl)
  have hj0 : 0 ≤ j := zero_le_one.trans hj
  have heq : (l : ℝ) = j * n := (div_mul_cancel₀ _ sn.pos.ne').symm
  have hbound (t : ℝ) (ht : 0 < t) :
      t * (d.a l - d.a n * j) ≤ Real.log ((5:ℝ)^n) * j := by
    have hx : Real.exp (t * d.a l) ≤ ((5:ℝ)^n * Real.exp (t * d.a n)) ^ j :=
      (axes.ground_le sl ht).trans ((axes.space_le sn sl ht hj heq).trans
        (Real.rpow_le_rpow (axes.pos sn ht).le (trace_upper n ht) hj0))
    rw [← Real.exp_log (by positivity : 0 < (5:ℝ)^n), ← Real.exp_add,
      ← Real.exp_mul, Real.exp_le_exp] at hx
    linarith only [hx]
  have ha : d.a l ≤ d.a n * j := by
    by_contra! hb
    have hp := sub_pos.mpr hb
    let c := Real.log ((5:ℝ)^n) * j
    have hc : 0 < |c| + 1 := by positivity
    have h := hbound _ (div_pos hc hp)
    rw [div_mul_cancel₀ _ hp.ne'] at h
    exact (not_lt.mpr h) ((le_abs_self c).trans_lt (lt_add_one _))
  rw [density_formula sn, density_formula sl, neg_div, neg_div, neg_le_neg_iff,
    div_le_iff₀ sl.pos]
  convert ha using 1
  unfold j
  ring

/-- Spectral weights of a trial vector need only be nonnegative. They may
include any overall normalization. -/
def test (n : ℕ) (w : Rank n → ℝ) (y : ℝ) :=
  ∑ i, w i * (energy 1 n i + n * k - y) * (energy 1 n i + n * k - y - 2/n)

theorem test_ground {n : ℕ} (hn : 4 ≤ n) (en : Even n)
    {w : Rank n → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ test n w (shiftedGround n) := by
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : i.val = 0
  · have he : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi
    rw [he, shiftedGround, sub_self, mul_zero, zero_mul]
  have hg := fixed_floor hn en i hi
  rw [shiftedGround, add_sub_add_right_eq_sub]
  exact mul_nonneg (mul_nonneg (hw i) (le_trans (by positivity) hg)) (sub_nonneg.mpr hg)

/-- A pair of negative endpoint tests excludes every point between them. -/
theorem exclude {n : ℕ} (hn : 4 ≤ n) (en : Even n)
    {w : Rank n → ℝ} (hw : ∀ i, 0 ≤ w i) {a b : ℝ} (ha : a ≤ shiftedGround n)
    (left : test n w a < 0) (right : test n w b < 0) : b < shiftedGround n := by
  have hx := test_ground hn en hw
  rcases ha.eq_or_lt with rfl | hax
  · exact False.elim (left.not_ge hx)
  by_contra! hxb
  have hc : (b-a) * test n w (shiftedGround n) ≤
      (b-shiftedGround n) * test n w a + (shiftedGround n-a) * test n w b := by
    simp only [test, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have err := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hax.le.trans hxb)) (hw i))
      (mul_nonneg (sub_nonneg.mpr hax.le) (sub_nonneg.mpr hxb))
    linarith only [err]
  have hpos := mul_nonneg (sub_nonneg.mpr (hax.le.trans hxb)) hx
  have hneg := add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxb) left.le)
    (mul_neg_of_pos_of_neg (sub_pos.mpr hax) right)
  exact hneg.not_ge (hpos.trans hc)

/-- One complete relay step, allowing the incoming bound to be rounded down. -/
theorem relay {n l : ℕ} (hn : 4 ≤ n) (en : Even n) (hl : 4 ≤ l) (el : Even l)
    (hnl : n ≤ l) {prev a b : ℝ} (lower : prev ≤ shiftedGround n)
    (incoming : a ≤ (prev / n) * l)
    {w : Rank l → ℝ} (hw : ∀ i, 0 ≤ w i)
    (left : test l w a < 0) (right : test l w b < 0) : b < shiftedGround l := by
  have h := (div_le_div_of_nonneg_right lower (Nat.cast_nonneg n)).trans
    (density_mono hn en hl el hnl)
  exact exclude hl el hw (incoming.trans ((le_div_iff₀ (RingSize.pos ⟨hl,el⟩)).mp h)) left right

/-- A strictly negative shifted trial energy gives the upper input directly. -/
theorem upper {n : ℕ} {w : Rank n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∑ i, w i * (energy 1 n i + n * k) < 0) : shiftedGround n < 0 := by
  by_contra! hx
  apply h.not_ge
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ?_
  exact hx.trans (add_le_add_left (sorted n 1 (show (⟨0,Fintype.card_pos⟩ : Rank n) ≤ i
    from Nat.zero_le _)) _)


/-! Last two energy relays using the rounded moment inequalities in Section 4.
The raw moments and the 164-site lower bound are external inputs here. -/

def oldShift : ℝ := 476124819623059 / 100000000000000

def base (n : ℕ) (i : Rank n) : ℝ := energy 1 n i + n * oldShift

def moment (n : ℕ) (w : Rank n → ℝ) (j : ℕ) : ℝ :=
  ∑ i, w i * (base n i)^j

def filtered (n : ℕ) (w : Rank n → ℝ) (t : ℝ) (i : Rank n) : ℝ :=
  w i * (1 - t * base n i)^2

private def curve (n : ℕ) (t y m0 m1 m2 m3 m4 : ℝ) : ℝ :=
  let a := n * (k - oldShift) - y
  let g := 2 / (n:ℝ)
  a * (a-g) * m0 + (2*a-g-2*t*a*(a-g)) * m1 +
    (1-2*t*(2*a-g)+t^2*a*(a-g)) * m2 + (-2*t+t^2*(2*a-g)) * m3 + t^2 * m4

private theorem from_moments (n : ℕ) (w : Rank n → ℝ) (t y : ℝ) :
    test n (filtered n w t) y =
      curve n t y (moment n w 0) (moment n w 1) (moment n w 2) (moment n w 3) (moment n w 4) := by
  simp only [test, filtered, curve, moment, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold base
  ring

private theorem signs224 {m0 m1 m2 : ℝ} (m3 m4 : ℝ)
    (h0 : 1.0175 ≤ m0) (h1 : -599 ≤ 1000000*m1)
    (h1' : 1000000*m1 ≤ -590) (h2 : 1000000*m2 ≤ 6.466) :
    curve 224 0 (-0.008288) m0 m1 m2 m3 m4 < 0 ∧
    curve 224 0 (-0.00132) m0 m1 m2 m3 m4 < 0 := by
  norm_num [curve, k, oldShift] at *
  constructor <;> linarith

private theorem signs312 {m0 m1 m2 m3 m4 : ℝ}
    (h0 : 1.00210 ≤ m0) (h1 : -88.976 ≤ 1000000*m1) (h2 : 1000000*m2 ≤ 8.11012)
    (h3 : 114.443 ≤ 1000000*m3) (h4 : 1000000*m4 ≤ 1872.61) :
    curve 312 0.0612 ((-0.00132/224)*312) m0 m1 m2 m3 m4 < 0 ∧
    curve 312 0.0612 (-0.000261) m0 m1 m2 m3 m4 < 0 := by
  norm_num [curve, k, oldShift] at *
  constructor <;> linarith

theorem last_two_steps (h164 : -0.006068 ≤ shiftedGround 164)
    {u : Rank 224 → ℝ} (hu : ∀ i, 0 ≤ u i)
    (u0 : 1.0175 ≤ moment 224 u 0) (u1 : -599 ≤ 1000000 * moment 224 u 1)
    (u1' : 1000000 * moment 224 u 1 ≤ -590) (u2 : 1000000 * moment 224 u 2 ≤ 6.466)
    {v : Rank 312 → ℝ} (hv : ∀ i, 0 ≤ v i)
    (v0 : 1.00210 ≤ moment 312 v 0) (v1 : -88.976 ≤ 1000000 * moment 312 v 1)
    (v2 : 1000000 * moment 312 v 2 ≤ 8.11012) (v3 : 114.443 ≤ 1000000 * moment 312 v 3)
    (v4 : 1000000 * moment 312 v 4 ≤ 1872.61) :
    -0.00132 < shiftedGround 224 ∧ -0.000261 < shiftedGround 312 := by
  have hu' := signs224 (moment 224 u 3) (moment 224 u 4) u0 u1 u1' u2
  have hlo : -0.00132 < shiftedGround 224 := by
    refine relay (a := -0.008288) (w := filtered 224 u 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) h164 (by norm_num)
      (fun i => mul_nonneg (hu i) (sq_nonneg _)) ?_ ?_
    · rw [from_moments]; exact hu'.1
    · rw [from_moments]; exact hu'.2
  have hv' := signs312 v0 v1 v2 v3 v4
  refine ⟨hlo, ?_⟩
  refine relay (a := (-0.00132/224)*312) (w := filtered 312 v 0.0612) (by decide)
    (by decide) (by decide) (by decide) (by decide) hlo.le (by norm_num)
    (fun i => mul_nonneg (hv i) (sq_nonneg _)) ?_ ?_
  · rw [from_moments]; exact hv'.1
  · rw [from_moments]; exact hv'.2

theorem audit {J : ℝ} (hJ : 0 < J)
    (heat : partition 224 8 ≤ 673/10)
    (lo224 : -(132/100000) ≤ shiftedGround 224)
    (lo312 : -(261/1000000) ≤ shiftedGround 312)
    (hi2496 : shiftedGround 2496 ≤ 0) :
    ∃ c : ℝ, J/6200 < c ∧ ∀ n : ℕ, 4 ≤ n → Even n → ∀ i : Rank n, i.val ≠ 0 →
      energy J n ⟨0, Fintype.card_pos⟩ + c < energy J n i := by
  rw [partition_eq, show (673:ℝ)/10 = 67.3 by norm_num] at heat
  rw [x_eq, show (132:ℝ)/100000 = 0.00132 by norm_num] at lo224
  rw [x_eq, show (261:ℝ)/1000000 = 0.000261 by norm_num] at lo312
  rw [x_eq] at hi2496
  have result := SpinTwoRing.periodic_gap hJ heat lo224 lo312 hi2496
  have bdd : BddBelow ((fun n => SpinTwoRing.E J n 1 - SpinTwoRing.E J n 0) ''
      {n : ℕ | 4 ≤ n ∧ Even n}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have h := sorted n J (show (⟨0, Fintype.card_pos⟩ : Rank n) ≤ ⟨1, usable n hn.1⟩
      from Nat.zero_le _)
    rw [in_range, in_range] at h
    exact sub_nonneg.mpr h
  obtain ⟨c, hc, hc'⟩ := exists_between result
  refine ⟨c, hc, ?_⟩
  intro n hn hev i hi
  have hgap : c < SpinTwoRing.E J n 1 - SpinTwoRing.E J n 0 :=
    hc'.trans_le (csInf_le bdd ⟨n, ⟨hn, hev⟩, rfl⟩)
  have h : (⟨1, usable n hn⟩ : Rank n) ≤ i := Nat.one_le_iff_ne_zero.mpr hi
  refine lt_of_lt_of_le ?_ (sorted n J h)
  rw [in_range, in_range, add_comm]
  exact lt_sub_iff_add_lt.mp hgap

#check IndependentAudit.ring_entry
#check IndependentAudit.rank_count
#check IndependentAudit.partition_eq
#check IndependentAudit.fixed_floor
#check IndependentAudit.density_mono
#check IndependentAudit.relay
#check IndependentAudit.upper
#check IndependentAudit.last_two_steps
#check IndependentAudit.audit
#print axioms IndependentAudit.ring_entry
#print axioms IndependentAudit.rank_count
#print axioms IndependentAudit.partition_eq
#print axioms IndependentAudit.fixed_floor
#print axioms IndependentAudit.density_mono
#print axioms IndependentAudit.relay
#print axioms IndependentAudit.upper
#print axioms IndependentAudit.last_two_steps
#print axioms IndependentAudit.audit

end IndependentAudit
