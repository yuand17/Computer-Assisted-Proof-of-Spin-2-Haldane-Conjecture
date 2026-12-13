import Haldane.Axes

/-!
# From the two raw lists to the normalized axes

For each allowed length the thermal tail consists of the Boltzmann factors
at unit time, relative to the ground energy. For each fixed positive time
the spatial tail consists of transfer moduli, without normalization. Both
lists may be padded with zeros. The first three tail entries are copies of
a largest excited entry. This is an ordering convention, not a restriction
on subsequent degeneracies.

Both trace identities are stated with `HasSum`. In particular, a divergent
series cannot satisfy a trace identity by the default value of `tsum`.
-/

noncomputable section
namespace Haldane
open Real

/-- A countable list with three copies of its maximum at indices 0, 1, 2. -/
structure TripleTail where
  w : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ w i
  top : ∀ i, w i ≤ w 0
  second : w 1 = w 0
  third : w 2 = w 0

/-- Physical hypotheses for the scalar recursion, in units of the exchange.
The thermal sum omits the ground state. The spatial sum omits the leading
transfer modulus. The spatial list at a fixed time works for *all* even
lengths, including lengths congruent to two modulo four. -/
structure TraceLists (D : Data) where
  gap_nonneg : ∀ {n}, RingSize n → 0 ≤ D.gap n
  thermal : ℕ → TripleTail
  thermal_first : ∀ {n}, RingSize n → (thermal n).w 0 = exp (-D.gap n)
  thermal_trace : ∀ {n t}, RingSize n → 0 < t →
    HasSum (fun i => (thermal n).w i ^ t) (D.F n t / exp (t * D.a n) - 1)
  rho : ℝ → ℝ
  spatial : ℝ → TripleTail
  rho_pos : ∀ {t}, 0 < t → 0 < rho t
  spatial_top : ∀ {t}, 0 < t → (spatial t).w 0 ≤ rho t
  spatial_trace : ∀ {n t}, RingSize n → 0 < t →
    HasSum (fun i => (spatial t).w i ^ n) (D.F n t - rho t ^ n)

/-- The finite initialization and prefix proof also use the fixed-size comparison. -/
structure Spectra (D : Data) extends TraceLists D where
  floor : ∀ {n}, RingSize n → 2 / (n : ℝ) ≤ D.gap n

namespace TripleTail
variable (r : TripleTail) {s h Z : ℝ}

private theorem total_pos (hh : 0 < h)
    (hZ : HasSum (fun i => r.w i ^ s) (Z - h)) : 0 < Z := by
  have := hZ.nonneg fun i => Real.rpow_nonneg (r.nonneg i) s
  linarith

/-- Normalize the powered tail and a distinguished leading weight `h` by
their common sum `Z`. -/
def normalize (hs : 0 < s) (hh : 0 < h) (hmax : r.w 0 ^ s ≤ h)
    (hZ : HasSum (fun i => r.w i ^ s) (Z - h)) : Law where
  x := h / Z
  b i := r.w i ^ s / Z
  xpos := div_pos hh (r.total_pos hh hZ)
  nonneg i := div_nonneg (Real.rpow_nonneg (r.nonneg i) s) (r.total_pos hh hZ).le
  head i := div_le_div_of_nonneg_right
    ((Real.rpow_le_rpow (r.nonneg i) (r.top i) hs.le).trans hmax) (r.total_pos hh hZ).le
  total := by
    simpa only [sub_div, div_self (r.total_pos hh hZ).ne'] using hZ.div_const Z
  triple i := by
    have h3 := sum_le_hasSum (Finset.range 3)
      (fun k _ => Real.rpow_nonneg (r.nonneg k) s) hZ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, r.second, r.third] at h3
    have hp : 3 * r.w i ^ s ≤ Z - h := by
      linarith [Real.rpow_le_rpow (r.nonneg i) (r.top i) hs.le]
    have hpos := r.total_pos hh hZ
    rw [← mul_div_assoc, ← div_self hpos.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hp hpos.le

/-- Reweighting by `j` computes a new trace from the old trace and the
`j`th power sum of its normalized weights. -/
theorem scale {W j : ℝ} (hs : 0 < s) (hh : 0 < h) (hmax : r.w 0 ^ s ≤ h)
    (hZ : HasSum (fun i => r.w i ^ s) (Z - h))
    (hW : HasSum (fun i => r.w i ^ (j * s)) (W - h ^ j)) :
    W = Z ^ j * (r.normalize hs hh hmax hZ).moment j := by
  have hpos := r.total_pos hh hZ
  have ht : HasSum (fun i => (r.w i ^ s / Z) ^ j) ((W - h ^ j) / Z ^ j) := by
    convert hW.div_const (Z ^ j) using 1
    funext i
    rw [Real.div_rpow (Real.rpow_nonneg (r.nonneg i) _) hpos.le,
        ← Real.rpow_mul (r.nonneg i), mul_comm s j]
  change W = Z ^ j * ((h / Z) ^ j + ∑' i, (r.w i ^ s / Z) ^ j)
  rw [ht.tsum_eq, Real.div_rpow hh.le hpos.le, ← add_div, add_sub_cancel]
  exact (mul_div_cancel₀ W (Real.rpow_pos_of_pos hpos j).ne').symm

end TripleTail

namespace TraceLists
variable {D : Data} (sp : TraceLists D)

include sp in
theorem pos {n : ℕ} {t : ℝ} (hn : RingSize n) (ht : 0 < t) : 0 < D.F n t := by
  have htail := (sp.spatial_trace hn ht).nonneg fun i => pow_nonneg ((sp.spatial t).nonneg i) n
  exact (pow_pos (sp.rho_pos ht) n).trans_le (sub_nonneg.mp htail)

theorem thermal_first_pow {n : ℕ} {t : ℝ} (hn : RingSize n) :
    (sp.thermal n).w 0 ^ t = exp (-t * D.gap n) := by
  rw [sp.thermal_first hn, ← Real.exp_mul]
  congr 1
  ring

private theorem thermal_max {n : ℕ} {t : ℝ} (hn : RingSize n) (ht : 0 < t) :
    (sp.thermal n).w 0 ^ t ≤ 1 := by
  have hg := sp.gap_nonneg hn
  rw [sp.thermal_first_pow hn, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hg

def time (n : ℕ) (t : ℝ) (hn : RingSize n) (ht : 0 < t) : Law :=
  (sp.thermal n).normalize ht one_pos (sp.thermal_max hn ht) (sp.thermal_trace hn ht)

private theorem spatial_max {n : ℕ} {t : ℝ} (ht : 0 < t) :
    (sp.spatial t).w 0 ^ (n : ℝ) ≤ sp.rho t ^ n := by
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ ((sp.spatial t).nonneg 0) (sp.spatial_top ht) n

private theorem spatial_sum {n : ℕ} {t : ℝ} (hn : RingSize n) (ht : 0 < t) :
    HasSum (fun i => (sp.spatial t).w i ^ (n : ℝ)) (D.F n t - sp.rho t ^ n) := by
  simpa only [Real.rpow_natCast] using sp.spatial_trace hn ht

def space (n : ℕ) (t : ℝ) (hn : RingSize n) (ht : 0 < t) : Law :=
  (sp.spatial t).normalize hn.pos (pow_pos (sp.rho_pos ht) n)
    (sp.spatial_max ht) (sp.spatial_sum hn ht)

private theorem time_scale {n : ℕ} {t j : ℝ} (hn : RingSize n) (ht : 0 < t) (hj : 1 ≤ j) :
    D.F n (j * t) = D.F n t ^ j * (sp.time n t hn ht).moment j := by
  have hjt : 0 < j * t := mul_pos (by linarith) ht
  have hW : HasSum (fun i => (sp.thermal n).w i ^ (j * t))
      (D.F n (j * t) / exp (j * t * D.a n) - (1 : ℝ) ^ j) := by
    rw [Real.one_rpow]
    exact sp.thermal_trace hn hjt
  have he := (sp.thermal n).scale ht one_pos (sp.thermal_max hn ht) (sp.thermal_trace hn ht) hW
  rw [Real.div_rpow (sp.pos hn ht).le (Real.exp_pos _).le, ← Real.exp_mul,
    show t * D.a n * j = j * t * D.a n by ring, div_mul_eq_mul_div] at he
  exact (div_left_inj' (Real.exp_pos _).ne').mp he

private theorem space_scale {n L : ℕ} {t j : ℝ} (hn : RingSize n) (hL : RingSize L)
    (ht : 0 < t) (he : (L : ℝ) = j * (n : ℝ)) :
    D.F L t = D.F n t ^ j * (sp.space n t hn ht).moment j := by
  have hW : HasSum (fun i => (sp.spatial t).w i ^ (j * (n : ℝ)))
      (D.F L t - (sp.rho t ^ n) ^ j) := by
    rw [← Real.rpow_natCast (sp.rho t) n, ← Real.rpow_mul (sp.rho_pos ht).le,
      mul_comm (n : ℝ) j, ← he, Real.rpow_natCast]
    exact sp.spatial_sum hL ht
  exact (sp.spatial t).scale hn.pos (pow_pos (sp.rho_pos ht) n) (sp.spatial_max ht)
    (sp.spatial_sum hn ht) hW

/-- The two raw trace representations imply every normalized identity used
by the analytic recursion. No moment or scaling inequality is assumed. -/
def scaling : Scaling D where
  pos := sp.pos
  time := sp.time
  space := sp.space
  ground := by
    intro n t hn ht
    change 1 / (D.F n t / exp (t * D.a n)) = _
    rw [div_div_eq_mul_div, one_mul]
  excited := by
    intro n t hn ht i
    change (sp.thermal n).w i ^ t / (D.F n t / exp (t * D.a n)) ≤
      exp (-t * D.gap n) * (1 / (D.F n t / exp (t * D.a n)))
    rw [← mul_div_assoc, mul_one, ← sp.thermal_first_pow hn]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow ((sp.thermal n).nonneg i) ((sp.thermal n).top i) ht.le)
      (div_pos (sp.pos hn ht) (Real.exp_pos _)).le
  first := by
    intro n t hn ht
    refine ⟨0, ?_⟩
    change (sp.thermal n).w 0 ^ t / (D.F n t / exp (t * D.a n)) =
      exp (-t * D.gap n) * (1 / (D.F n t / exp (t * D.a n)))
    rw [sp.thermal_first_pow hn, ← mul_div_assoc, mul_one]
  scale_time := sp.time_scale
  scale_space := fun hn hL ht _ he => sp.space_scale hn hL ht he

end TraceLists

def Spectra.axes {D : Data} (sp : Spectra D) : Axes D where
  toScaling := sp.toTraceLists.scaling
  floor := sp.floor

end Haldane
