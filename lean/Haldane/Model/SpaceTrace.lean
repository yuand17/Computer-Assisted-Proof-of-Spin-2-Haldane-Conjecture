import Haldane.Model.SpaceTransfer
import Haldane.Model.TimeLimit
import Haldane.Model.SpatialLimit

/-!
# Spatial power sums of the spin-two partition function

The depth tending to infinity is the same for every length. The second
moment bounds the finite spectra, and all moments of even order at least
four pass to the limit. The finite equalities at ranks 1, 2, 3 survive
the same subsequence. Separating rank 0 then gives the recursion input.
-/
namespace Haldane.Model
open Filter

/-- One common sequence at each fixed positive time, before applying the shift. -/
theorem spatial_spectrum (t : ℝ) (ht : 0 < t) :
    ∃ u, RankedLimit (fun n => model.partitionFunction n t) u ∧ TripleRank u := by
  choose r hr htr using checkerboard_ranks t ht
  obtain ⟨u, hu, φ, _, hφ⟩ :=
    ranked_subseq (Z := fun n => model.partitionFunction n t) hr (timeTrace_limit t ht)
  have h := tendsto_pi_nhds.mp hφ
  refine ⟨u, hu, ?_, ?_⟩
  · refine tendsto_nhds_unique (h 1) ((h 2).congr' (Eventually.of_forall ?_))
    exact fun i => (htr (φ i)).1.symm
  · refine tendsto_nhds_unique (h 2) ((h 3).congr' (Eventually.of_forall ?_))
    exact fun i => (htr (φ i)).2.symm

/-- The shift multiplies every spatial weight by the same positive number. -/
private theorem shifted_spectrum (t : ℝ) :
    ∃ r : ℕ → ℝ, (∀ i, 0 ≤ r i) ∧ Antitone r ∧ TripleRank r ∧
      (0 < t → 0 < r 0 ∧ ∀ n, RingSize n →
        HasSum (fun i => r i ^ n) (SpinTwo.shiftedTrace 1 (levels model) n t)) := by
  by_cases ht : 0 < t
  · obtain ⟨u, hu, e1, e2⟩ := spatial_spectrum t ht
    let c := Real.exp (-t * SpinTwo.K)
    have hc : 0 < c := Real.exp_pos _
    have hu0 : 0 < u 0 := by
      by_contra! h0
      have hu' : HasSum (fun i => u i ^ (2*2)) 0 := by
        apply hasSum_zero.congr_fun
        intro i
        rw [((hu.2.1 (Nat.zero_le i)).trans h0).antisymm (hu.1 i)]
        norm_num
      exact (model.partitionFunction_pos (2*2) t).ne' ((hu.2.2.2 2 le_rfl).unique hu')
    refine ⟨fun i => c * u i, fun i => mul_nonneg hc.le (hu.1 i),
      fun _ _ hle => mul_le_mul_of_nonneg_left (hu.2.1 hle) hc.le,
      ⟨congrArg (c * ·) e1, congrArg (c * ·) e2⟩, fun _ => ⟨mul_pos hc hu0, ?_⟩⟩
    intro n hn
    obtain ⟨m,hm⟩ := hn.2
    rw [← two_mul] at hm
    have h2 : 2 ≤ m := by have := hn.1; omega
    rw [shiftedTrace_eq, show -t * (↑n * SpinTwo.K) = ↑n * (-t * SpinTwo.K) by ring,
      Real.exp_nat_mul, hm]
    apply ((hu.2.2.2 m h2).mul_left (c ^ (2*m))).congr_fun
    exact fun i => mul_pow c (u i) _
  · exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ _ => le_rfl, ⟨rfl,rfl⟩, fun h => False.elim (ht h)⟩

/-- The spatial input for the explicit Hamiltonian with unit coupling. -/
theorem space_trace : Nonempty (SpinTwo.SpaceTrace 1 (levels model)) := by
  choose r hr using shifted_spectrum
  refine ⟨⟨fun t => r t 0, fun t =>
     ⟨fun i => r t (i+1), fun i => (hr t).1 _,
      fun i => (hr t).2.1 (by omega), (hr t).2.2.1.1.symm,
      ((hr t).2.2.1.1.trans (hr t).2.2.1.2).symm⟩,
      fun {t} ht => ((hr t).2.2.2 ht).1,
      fun {t} _ => (hr t).2.1 (by decide : 0 ≤ 1), ?_⟩⟩
  intro n t hn ht
  simpa only [Finset.range_one, Finset.sum_singleton] using
    (hasSum_nat_add_iff' 1).mpr (((hr t).2.2.2 ht).2 n hn)

end Haldane.Model
