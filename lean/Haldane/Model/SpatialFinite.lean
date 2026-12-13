import Haldane.Model.Levels

/-! Ranked spatial weights at each finite Trotter depth. -/
noncomputable section
namespace Haldane.Model
open CertifiedGaps Matrix
open scoped ComplexOrder

/-- A decreasing list of nonnegative weights with the specified even power sums. -/
def Ranked (Z : ℕ → ℝ) (r : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ Antitone r ∧
    ∀ m : ℕ, 1 ≤ m → HasSum (fun i => r i ^ (2*m)) (Z (2*m))

/-- Multiplicity of the first weight below the distinguished head. -/
def TripleRank (r : ℕ → ℝ) : Prop := r 1 = r 2 ∧ r 2 = r 3

section Finite
variable {𝕜 D : Type*} [RCLike 𝕜] [Fintype D] [DecidableEq D] {T : Matrix D D 𝕜}

/-- Ordered square roots of transfer eigenvalues, extended by zero. -/
def finiteRanks (hT : T.PosSemidef) (i : ℕ) : ℝ :=
  if hi : i < Fintype.card D then Real.sqrt (hT.1.eigenvalues₀ ⟨i,hi⟩) else 0

theorem finiteRanks_nonneg (hT : T.PosSemidef) (i : ℕ) : 0 ≤ finiteRanks hT i := by
  unfold finiteRanks
  split <;> positivity

theorem finiteRanks_antitone (hT : T.PosSemidef) : Antitone (finiteRanks hT) := by
  intro i j hij
  by_cases hj : j < Fintype.card D
  · rw [finiteRanks, finiteRanks, dite_eq_left hj, dite_eq_left (hij.trans_lt hj)]
    exact Real.sqrt_le_sqrt (hT.1.eigenvalues₀_antitone hij)
  · rw [finiteRanks, dite_eq_right hj]
    exact finiteRanks_nonneg hT _

open Unitary in
private theorem trace_power_eq (hT : T.IsHermitian) (m : ℕ) :
    trace (T^m) = RCLike.ofReal (∑ i, hT.eigenvalues i ^ m) := by
  conv_lhs => rw [hT.spectral_theorem, ← map_pow, diagonal_pow, conjStarAlgAut_apply]
  rw [trace_mul_cycle, coe_star_mul_self, Matrix.one_mul, trace_diagonal, RCLike.ofReal_sum]
  simp only [RCLike.ofReal_pow, Pi.pow_apply, Function.comp_apply]

theorem finiteRanks_hasSum (hT : T.PosSemidef) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun i => finiteRanks hT i ^ (2*m)) (RCLike.re (trace (T^m))) := by
  let e : Fin (Fintype.card D) ≃ D := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hsum := hasSum_sum_of_ne_finset_zero (f := fun i => finiteRanks hT i ^ (2*m))
    (L := SummationFilter.unconditional ℕ) (s := Finset.range (Fintype.card D)) fun i hi => by
      simp only [Finset.mem_range] at hi
      rw [finiteRanks, dite_eq_right hi, zero_pow (by omega : 2*m ≠ 0)]
  convert hsum using 1
  rw [trace_power_eq hT.1, RCLike.ofReal_re, Finset.sum_range, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : hT.1.eigenvalues (e i) = hT.1.eigenvalues₀ i := by
    simp only [e, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  rw [finiteRanks, dite_eq_left i.isLt, pow_mul]
  change _ = (Real.sqrt (hT.1.eigenvalues₀ i) ^ 2) ^ m
  rw [← he, Real.sq_sqrt (hT.eigenvalues_nonneg _)]

end Finite

variable (R : RPRing (Fin 5) (Fin 3)) (β : ℝ)

/-- The concrete transfer on the auxiliary words of a single Trotter slice. -/
def trotterRanks (p : ℕ) : ℕ → ℝ :=
  finiteRanks (posSemidef_conjTranspose_mul_self (R.cellTransfer p (β / p)))

theorem trotterRanks_ranked (hβ : 0 < β) (p : ℕ) :
    Ranked (R.trotterTrace p β) (trotterRanks R β p) := by
  refine ⟨finiteRanks_nonneg _, finiteRanks_antitone _, fun m hm => ?_⟩
  have hτ : 0 ≤ β / p := by positivity
  rw [RPRing.trotterTrace, R.trace_trotterSlice_pow_eq_trace_transfer hm hτ,
    ← R.conjTranspose_cellTransfer]
  exact finiteRanks_hasSum _ hm

theorem ranked_trotter (hβ : 0 < β) (p : ℕ) :
    ∃ r, Ranked (R.trotterTrace p β) r :=
  ⟨_, trotterRanks_ranked R β hβ p⟩

end Haldane.Model
