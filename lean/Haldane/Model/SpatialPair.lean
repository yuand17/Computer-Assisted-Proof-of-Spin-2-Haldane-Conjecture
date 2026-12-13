import Haldane.Model.SpatialFinite
import Mathlib.Analysis.Matrix.Order

/-! The central positive transfer for a pair of alternating layers.
The cyclic identity uses no inverse of either layer and remains valid
for singular positive semidefinite factors. -/
noncomputable section
namespace Haldane.Model
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

def central (A B : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 := CFC.sqrt A * B * CFC.sqrt A

theorem central_pos {A B : Matrix ι ι 𝕜} (_ha : A.PosSemidef) (hb : B.PosSemidef) :
    (central A B).PosSemidef := by
  have hh : (CFC.sqrt A).IsHermitian := (CFC.sqrt_nonneg A).posSemidef.1
  simpa only [central, hh.eq] using hb.conjTranspose_mul_mul_same (CFC.sqrt A)

private theorem trace_cyclic_power (X Y : Matrix ι ι 𝕜) (m : ℕ) :
    trace ((X*Y)^m) = trace ((Y*X)^m) := by
  cases m with
  | zero => simp only [pow_zero]
  | succ m =>
    rw [pow_succ, ← Matrix.mul_assoc, mul_pow_mul, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, pow_succ]

theorem trace_pair_power {A B : Matrix ι ι 𝕜} (ha : A.PosSemidef) (m : ℕ) :
    trace ((A*B)^m) = trace ((central A B)^m) := by
  rw [central, trace_cyclic_power (CFC.sqrt A * B) (CFC.sqrt A), ← Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self A ha.nonneg]

/-- A triple in the finite spectrum survives taking nonnegative square
roots and appending the zero tail. -/
theorem triple_of_finite {T : Matrix ι ι 𝕜} (ht : T.PosSemidef)
    (hs : ∀ i j k : Fin (Fintype.card ι), i.val = 1 → j.val = 2 → k.val = 3 →
      ht.1.eigenvalues₀ i = ht.1.eigenvalues₀ j ∧ ht.1.eigenvalues₀ j = ht.1.eigenvalues₀ k)
    (h4 : 4 ≤ Fintype.card ι) : TripleRank (finiteRanks ht) := by
  have h1 : 1 < Fintype.card ι := by omega
  have h2 : 2 < Fintype.card ι := by omega
  have h3 : 3 < Fintype.card ι := by omega
  obtain ⟨hij,hjk⟩ := hs ⟨1,h1⟩ ⟨2,h2⟩ ⟨3,h3⟩ rfl rfl rfl
  simp only [TripleRank, finiteRanks, h1, h2, h3, dite_true, hij, hjk, and_self]

/-- Transfer from a finite pair to a ranked list, for either coefficient field. -/
theorem ranked_pair {A B : Matrix ι ι 𝕜} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {Z : ℕ → ℝ}
    (htr : ∀ m : ℕ, 1 ≤ m → Z (2*m) = RCLike.re (trace ((A*B)^m)))
    (hs : ∀ i j k : Fin (Fintype.card ι), i.val = 1 → j.val = 2 → k.val = 3 →
      (central_pos ha hb).1.eigenvalues₀ i = (central_pos ha hb).1.eigenvalues₀ j ∧
      (central_pos ha hb).1.eigenvalues₀ j = (central_pos ha hb).1.eigenvalues₀ k)
    (h4 : 4 ≤ Fintype.card ι) : ∃ r, Ranked Z r ∧ TripleRank r := by
  let ht := central_pos ha hb
  refine ⟨finiteRanks ht, ⟨finiteRanks_nonneg ht, finiteRanks_antitone ht, ?_⟩,
    triple_of_finite ht hs h4⟩
  intro m hm
  rw [htr m hm, trace_pair_power ha]
  exact finiteRanks_hasSum ht hm

theorem real_ranked_pair {A B : Matrix ι ι ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {Z : ℕ → ℝ}
    (htr : ∀ m : ℕ, 1 ≤ m → Z (2*m) = trace ((A*B)^m))
    (hs : ∀ i j k : Fin (Fintype.card ι), i.val = 1 → j.val = 2 → k.val = 3 →
      (central_pos ha hb).1.eigenvalues₀ i = (central_pos ha hb).1.eigenvalues₀ j ∧
      (central_pos ha hb).1.eigenvalues₀ j = (central_pos ha hb).1.eigenvalues₀ k)
    (h4 : 4 ≤ Fintype.card ι) : ∃ r, Ranked Z r ∧ TripleRank r :=
  ranked_pair ha hb htr hs h4

end Haldane.Model
