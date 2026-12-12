import SpinPower

/-! Pass the width comparison through spatial power-sum limits.
A physical construction of the approximating lists, including their
multiplicity bound, is separate from these limit arguments. -/

namespace SpinTwo.Chain

open Finset Real Set Filter Topology
noncomputable section
set_option maxRecDepth 5000

/-- A single list at each depth and inverse temperature serves every
even length. The largest tail weight is at most a third of the tail
mass after raising entries to any allowed width. This follows from
three copies of the largest excited weight at each depth. -/
def SpatialMomentLimits : Prop :=
  ∀ (T : ℝ), 0 < T →
    ∃ d : ℕ → ℕ, ∃ r : (s : ℕ) → Fin (d s+1) → ℝ,
    ∃ g : (s : ℕ) → Fin (d s+1),
      (∀ s i, 0 ≤ r s i) ∧ (∀ s i, r s i ≤ r s (g s)) ∧
      (∀ n : ℕ, 4 ≤ n → n%2 = 0 → ∀ s i, i ≠ g s →
        3*r s i^n ≤ (∑ j, r s j^n)-r s (g s)^n) ∧
      (∀ n : ℕ, 4 ≤ n → n%2 = 0 →
        Tendsto (fun s => ∑ i, r s i^n) atTop (𝓝 (Z n T)))

theorem SpatialMomentLimits.toMomentLimit (h : SpatialMomentLimits) : MomentLimit := by
  intro k hk
  have kpos : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨d,r,g,nn,top,cap,limit⟩ := h k kpos
  refine ⟨d,r,nn,?_⟩
  intro n size even
  have out := limit n size even
  rw [Z, dite_eq_left size] at out
  convert out using 2
  apply sum_congr rfl
  intro i _
  rw [← exp_nat_mul]
  congr 1
  ring

private theorem eventually_positive {f : ℕ → ℝ} {a : ℝ}
    (lim : Tendsto f atTop (𝓝 a)) (pos : 0 < a) : ∀ᶠ n in atTop, 0 < f n :=
  (tendsto_order.1 lim).1 _ pos

private theorem rpow_limit {f : ℕ → ℝ} {a j : ℝ}
    (lim : Tendsto f atTop (𝓝 a)) (aPos : 0 < a) :
    Tendsto (fun n => (f n)^j) atTop (𝓝 (a^j)) := by
  have continuity := Real.continuousAt_rpow_const a j (Or.inl aPos.ne')
  exact continuity.tendsto.comp lim

private theorem P_strict {q r : ℝ} (qpos : 0 < q) (rlo : q < r) (rhi : r < 1) :
    Tail.P r < Tail.P q := by
  have rpos := qpos.trans rlo
  unfold Tail.P
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_lt_mul_of_pos_left rhi qpos
  have prod := mul_pos (sub_pos.mpr rlo) (show 0 < 3+q+r-q*r by linarith)
  linarith only [prod]

/-- Taking limits first at a slightly weaker q value allows equality
at the input threshold. The comparison then tends to the requested q. -/
theorem spatial_numerator (limits : SpatialMomentLimits) {w L : ℕ} {T j q : ℝ}
    (wsize : 4 ≤ w) (wEven : w%2 = 0) (Lsize : 4 ≤ L) (LEven : L%2 = 0)
    (Tpos : 0 < T) (hj : 1 ≤ j) (aspect : (w:ℝ)*(2*j) = L)
    (hq : 0 < q) (qSmall : q ≤ 0.1)
    (ready : Tail.P q ≤ Z (2*w) T/(Z w T)^2) :
    Tail.crossed q (j-1)/(Tail.P q)^j ≤ Z L T/(Z (2*w) T)^j := by
  obtain ⟨d,r,g,nn,top,cap,lim⟩ := limits T Tpos
  have w2size : 4 ≤ 2*w := by omega
  have w2Even : (2*w)%2 = 0 := by omega
  have a := lim w wsize wEven
  have b := lim (2*w) w2size w2Even
  have z := lim L Lsize LEven
  have posA := Z_pos wsize T
  have posB := Z_pos w2size T
  have purity := b.div (a.pow 2) (pow_ne_zero _ posA.ne')
  have ans := z.div (rpow_limit b posB) (rpow_pos_of_pos posB j).ne'
  have weaker (u : ℝ) (qu : q < u) (u1 : u < 1) :
      Tail.crossed u (j-1)/(Tail.P u)^j ≤ Z L T/(Z (2*w) T)^j := by
    have hpre := (P_strict hq qu u1).trans_le ready
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ans
    filter_upwards [eventually_positive a posA, (tendsto_order.1 purity).1 _ hpre] with s aPos pur
    exact Purity.numerator_of_list (r s) (g s) (nn s) (top s) hj (hq.trans qu)
      (by linarith) aspect aPos (cap w wsize wEven s) pur.le
  have qc : q < 1 := by linarith
  have conP : ContinuousAt Tail.P q := by
    unfold Tail.P
    fun_prop (disch := positivity)
  have conC : ContinuousAt (fun u => Tail.crossed u (j-1)) q := by
    unfold Tail.crossed Tail.R
    fun_prop (disch := positivity)
  have con : ContinuousAt (fun u => Tail.crossed u (j-1)/(Tail.P u)^j) q := by
    have ppos : 0 < Tail.P q := by unfold Tail.P; positivity
    have pow : ContinuousAt (fun u => (Tail.P u)^j) q := by fun_prop (disch := positivity)
    exact conC.div pow (rpow_pos_of_pos ppos _).ne'
  have right : Tendsto (fun u => Tail.crossed u (j-1)/(Tail.P u)^j) (𝓝[>] q)
      (𝓝 (Tail.crossed q (j-1)/(Tail.P q)^j)) := con.continuousWithinAt
  apply le_of_tendsto_of_tendsto right tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin (a := q) (s := Ioi q),
    nhdsWithin_le_nhds (Iio_mem_nhds qc)] with u hu h1
  exact weaker u hu h1

theorem spatial_denominator (limits : SpatialMomentLimits) {n L : ℕ} {T j : ℝ}
    (nsize : 4 ≤ n) (nEven : n%2 = 0) (Lsize : 4 ≤ L) (LEven : L%2 = 0)
    (Tpos : 0 < T) (hj : 1 ≤ j) (aspect : (n:ℝ)*j = L) :
    Z L T ≤ (Z n T)^j := by
  obtain ⟨d,r,g,nn,top,cap,lim⟩ := limits T Tpos
  have low := lim n nsize nEven
  apply le_of_tendsto_of_tendsto (lim L Lsize LEven) (rpow_limit low (Z_pos nsize T))
  filter_upwards [eventually_positive low (Z_pos nsize T)] with s hs
  exact Purity.denominator_of_list (r s) (nn s) hj aspect hs

/-- This proves the one-sided extension in TailPurities from the
spatial transfer spectrum. No moment at an odd half-length is used. -/
theorem spatial_wide (limits : SpatialMomentLimits) (w : ℕ) (T q : ℝ)
    (size : 2000 ≤ w) (even : w%2 = 0) (time : 0 < T) (hq : 0 < q)
    (small : q ≤ 0.1) (ready : Tail.P q ≤ corner w T) :
    Tail.crossed q (1/w) ≤ thermal (2*w+2) T := by
  let j : ℝ := 1+1/w
  have wsize : 4 ≤ w := by omega
  have asize : 4 ≤ 2*w := by omega
  have bsize : 4 ≤ 2*w+2 := by omega
  have aEven : (2*w)%2 = 0 := by omega
  have bEven : (2*w+2)%2 = 0 := by omega
  have wp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hj : 1 ≤ j := by dsimp [j]; linarith only [show 0 ≤ 1/(w:ℝ) by positivity]
  have aspect : (w:ℝ)*(2*j) = ↑(2*w+2) := by
    dsimp [j]
    push_cast
    field_simp
  have asp : ((2*w:ℕ):ℝ)*j = ↑(2*w+2) := by
    convert aspect using 1
    push_cast
    ring
  have eq : j-1 = 1/(w:ℝ) := by dsimp [j]; ring
  have num := spatial_numerator limits wsize even bsize bEven
    (show 0 < 2*T by positivity) hj aspect hq small (ready.trans (min_le_right _ _))
  have denom := spatial_denominator limits asize aEven bsize bEven time hj asp
  have out := Purity.crossing_algebra (Z_pos asize T) (Z_pos bsize T)
    (Z_pos asize (2*T)) (Z_pos bsize (2*T)).le hq hj (ready.trans (min_le_left _ _)) denom num
  rwa [eq] at out

/-- Three distinct states at the largest excited weight give the
tail bound at each width without assuming a spectral gap size. -/
theorem spatial_triplet_cap {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (g : ι) (f : Fin 3 → ι) {v : ℝ}
    (nn : ∀ i, 0 ≤ r i) (inj : Function.Injective f)
    (top : ∀ i, i ≠ g → r i ≤ v)
    (eq : ∀ j, f j ≠ g ∧ r (f j) = v) (n : ℕ) :
    ∀ i, i ≠ g → 3*r i^n ≤ (∑ k, r k^n)-r g^n := by
  intro i hi
  have sum : ∑ k ∈ univ.erase g, r k^n = (∑ k, r k^n)-r g^n :=
    (eq_sub_iff_add_eq).mpr (sum_erase_add _ (fun k => r k^n) (mem_univ _))
  rw [← sum]
  calc
    _ ≤ 3*v^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn i) (top i hi) _) (by norm_num)
    _ = ∑ j : Fin 3, r (f j)^n := by
      simp [(show ∀ j, r (f j) = v from fun j => (eq j).2)]
    _ = ∑ k ∈ univ.image f, r k^n := by rw [sum_image inj.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun a ha => by
          obtain ⟨j,_,rfl⟩ := mem_image.mp ha
          exact mem_erase.mpr ⟨(eq j).1,mem_univ _⟩)
        (fun a _ _ => pow_nonneg (nn a) _)

/-- One-sided widening no longer has to be supplied independently.
The spatial limit, physical sector data, original matrix certificates,
finite iteration, and simultaneous step remain explicit hypotheses. -/
theorem periodic_from_spatial_limits {x : ℤ → ℝ} {gap : ℕ → ℝ}
    (sector : SectorData x gap) (limit : SpatialMomentLimits)
    (data : Measurements x) (finite : FinitePurities x)
    (synchronized : ∀ (w : ℕ) (T q : ℝ), 2000 ≤ w → w%2 = 0 → 0 < T →
      0 < q → q ≤ 0.1 → Tail.P q ≤ corner w T →
      ∃ v : ℝ, 0 < v ∧ Tail.crossed q (2/w) ≤ Tail.P v ∧
        Tail.P (Tail.nextQ v (2/w)) ≤ corner (w+2) ((1+2/w)*T)) :
    ∃ c : ℝ, 1/6200 < c ∧ ∀ (N : ℕ) (h : 4 ≤ N), N%2 = 0 →
      ∃ g : State N, ∀ i : State N, i ≠ g → energy h g + c ≤ energy h i :=
  periodic_of_purities sector limit.toMomentLimit data finite ⟨synchronized,spatial_wide limit⟩

end
end SpinTwo.Chain

#print axioms SpinTwo.Chain.SpatialMomentLimits.toMomentLimit
#print axioms SpinTwo.Chain.spatial_numerator
#print axioms SpinTwo.Chain.spatial_denominator
#print axioms SpinTwo.Chain.spatial_wide
#print axioms SpinTwo.Chain.spatial_triplet_cap
#print axioms SpinTwo.Chain.periodic_from_spatial_limits
