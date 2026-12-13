import Haldane.Model.SpatialFinite
import Haldane.Model.SpatialUnique

/-!
# Passing from finite transfer spectra to a ranked limit

We use the second moment for compactness only. For each exponent 2m ≥ 4
the omitted tail after K ranks is bounded by rank K squared times the
(2m−2)-moment. This yields convergence of every even moment above 2
and uniqueness of the limit, without weak convergence of measures.
-/
namespace Haldane.Model
open Filter
open scoped Topology

/-- The limiting second moment may lose mass at zero. Higher moments
cannot do so, and the limiting list is square summable. -/
def RankedLimit (Z : ℕ → ℝ) (u : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ Antitone u ∧ Summable (fun i => u i ^ 2) ∧
  ∀ m : ℕ, 2 ≤ m → HasSum (fun i => u i ^ (2*m)) (Z (2*m))

private theorem rank_remainder {Z r : ℕ → ℝ} (h : Ranked Z r)
    (m K : ℕ) (hm : 2 ≤ m) :
    Z (2*m) ≤ (∑ i ∈ Finset.range K, r i ^ (2*m)) + r K ^ 2 * Z (2*(m-1)) := by
  have hp : HasSum (fun i : ℕ => if i < K then r i ^ (2*m) else 0)
      (∑ i ∈ Finset.range K, r i ^ (2*m)) := by
    have hv := hasSum_sum_of_ne_finset_zero
      (L := SummationFilter.unconditional ℕ)
      (f := fun i : ℕ => if i < K then r i ^ (2*m) else 0)
      (s := Finset.range K) (by intro i hi; simp [Finset.mem_range] at hi; simp [hi])
    rw [Finset.sum_ite_of_true (fun i hi => Finset.mem_range.mp hi)] at hv
    exact hv
  refine hasSum_le ?_ (h.2.2 m (by omega))
    (hp.add ((h.2.2 (m-1) (by omega)).mul_left (r K ^ 2)))
  intro i
  split
  · exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pow_nonneg (h.1 _) _))
  · rename_i hi
    rw [zero_add, show 2*m = 2 + 2*(m-1) by omega, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (h.1 _) (h.2.1 (le_of_not_gt hi)) _) (pow_nonneg (h.1 _) _)

variable {F r : ℕ → ℕ → ℝ} {Z u : ℕ → ℝ}

/-- Close the moment equations along any pointwise convergent sequence. -/
theorem ranked_limit_of_tendsto (h : ∀ p, Ranked (F p) (r p))
    (hF : ∀ m : ℕ, 1 ≤ m → Tendsto (fun p => F p (2*m)) atTop (𝓝 (Z (2*m))))
    (hr : Tendsto r atTop (𝓝 u)) : RankedLimit Z u := by
  have lim := tendsto_pi_nhds.mp hr
  have hu (i : ℕ) : 0 ≤ u i :=
    ge_of_tendsto (lim i) (Eventually.of_forall fun p => (h p).1 i)
  have hmono : Antitone u := fun _ _ e =>
    le_of_tendsto_of_tendsto' (lim _) (lim _) (fun p => (h p).2.1 e)
  have hpart (s : Finset ℕ) (m : ℕ) :
      Tendsto (fun p => ∑ i ∈ s, r p i ^ (2*m)) atTop (𝓝 (∑ i ∈ s, u i ^ (2*m))) :=
    tendsto_finsetSum s (fun i _ => (lim i).pow _)
  have hle (s : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
      ∑ i ∈ s, u i ^ (2*m) ≤ Z (2*m) :=
    le_of_tendsto_of_tendsto' (hpart s m) (hF m hm) fun p =>
      sum_le_hasSum s (fun i _ => pow_nonneg ((h p).1 i) _) ((h p).2.2 m hm)
  have hsq : Summable (fun i => u i ^ 2) :=
    summable_of_sum_le (fun i => sq_nonneg _) (fun s => hle s 1 le_rfl)
  refine ⟨hu, hmono, hsq, fun m hm => ?_⟩
  have htail (K : ℕ) : Z (2*m) ≤
      (∑ i ∈ Finset.range K, u i ^ (2*m)) + u K ^ 2 * Z (2*(m-1)) :=
    le_of_tendsto_of_tendsto' (hF m (by omega))
      ((hpart (Finset.range K) m).add (((lim K).pow 2).mul (hF (m-1) (by omega))))
      (fun p => rank_remainder (h p) m K hm)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => pow_nonneg (hu i) _)]
  have hlo := (tendsto_const_nhds (x := Z (2*m))).sub
    (hsq.tendsto_atTop_zero.mul_const (Z (2*(m-1))))
  rw [zero_mul, sub_zero] at hlo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun K => sub_le_iff_le_add.mpr (htail K)) (fun K => hle _ m (by omega))

theorem ranked_subseq (h : ∀ p, Ranked (F p) (r p))
    (hF : ∀ m : ℕ, 1 ≤ m → Tendsto (fun p => F p (2*m)) atTop (𝓝 (Z (2*m)))) :
    ∃ u, RankedLimit Z u ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (r ∘ φ) atTop (𝓝 u) := by
  obtain ⟨B,hB⟩ := (hF 1 le_rfl).bddAbove_range
  have hbox (p : ℕ) : r p ∈ Set.Icc (0 : ℕ → ℝ) (fun _ => Real.sqrt B) := by
    refine ⟨(h p).1, fun i => Real.le_sqrt_of_sq_le ?_⟩
    have he := sum_le_hasSum {i} (fun j _ => pow_nonneg ((h p).1 j) _)
      ((h p).2.2 1 le_rfl)
    rw [Finset.sum_singleton] at he
    exact he.trans (hB (Set.mem_range_self p))
  obtain ⟨u, _, φ, hφ, hu⟩ := isCompact_Icc.tendsto_subseq hbox
  refine ⟨u, ?_, φ, hφ, hu⟩
  exact ranked_limit_of_tendsto (F := F ∘ φ) (fun i => h (φ i))
    (fun m hm => (hF m hm).comp hφ.tendsto_atTop) hu

/-- The whole sequence converges rank by rank. Any putative exceptional
subsequence has a convergent subsubsequence with the same moments. -/
theorem ranked_tendsto (h : ∀ p, Ranked (F p) (r p))
    (hF : ∀ m : ℕ, 1 ≤ m → Tendsto (fun p => F p (2*m)) atTop (𝓝 (Z (2*m)))) :
    ∃ u, RankedLimit Z u ∧ Tendsto r atTop (𝓝 u) := by
  obtain ⟨u, hu, _⟩ := ranked_subseq h hF
  refine ⟨u,hu,?_⟩
  by_contra hbad
  obtain ⟨s, hs, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hbad
  choose ψ hψ hnot using frequently_atTop.mp hf
  have hψ' : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  obtain ⟨v, hv, φ, _, ht⟩ := ranked_subseq (F := F ∘ ψ) (r := r ∘ ψ) (Z := Z)
    (fun i => h (ψ i)) (fun m hm => (hF m hm).comp hψ')
  have heq : v = u := ranked_unique hv.1 hu.1 hv.2.1 hu.2.1
    (fun m hm => ⟨_, hv.2.2.2 m hm, hu.2.2.2 m hm⟩)
  subst v
  obtain ⟨k, hk⟩ := (ht.eventually (eventually_mem_set.mpr hs)).exists
  exact hnot (φ k) hk

end Haldane.Model
