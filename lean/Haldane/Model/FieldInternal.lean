import Haldane.Model.FieldCut

/-! The two reflected trial states preserve the contributions from their
respective interiors. Only the left and right Gram identities are used. -/
namespace Haldane.Model.Field
open Matrix

variable {ι : Type} [Fintype ι] {C P Q : Matrix ι ι ℂ}

theorem hs2_neg (A : Matrix ι ι ℂ) : hs2 (-A) = hs2 A := by
  simp only [hs2, conjTranspose_neg, neg_mul_neg]

theorem hs2_star (A : Matrix ι ι ℂ) : hs2 Aᴴ = hs2 A := by
  rw [hs2, hs2, conjTranspose_conjTranspose, trace_mul_comm]

theorem int_right (hQ : Q.IsHermitian) (hq : Q * Q = Cᴴ * C)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    hs2 (A * Q) = hs2 (C * A) ∧ hs2 (Q * A) = hs2 (C * A) := by
  have hr : hs2 (Q * A) = hs2 (C * A) := by
    rw [hs2, hs2, conjTranspose_mul, conjTranspose_mul, hQ.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ Q Q, hq, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Aᴴ * Cᴴ)]
  refine ⟨?_, hr⟩
  rw [← hs2_star (A * Q), conjTranspose_mul, hQ.eq, hA.eq, hr]

theorem int_left (hP : P.IsHermitian) (hp : P * P = C * Cᴴ)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    hs2 (A * P) = hs2 (A * C) ∧ hs2 (P * A) = hs2 (A * C) := by
  have h := int_right (C := Cᴴ) hP (by rw [conjTranspose_conjTranspose, hp]) A hA
  rw [← hs2_star (A * C), conjTranspose_mul, hA.eq]
  exact h

end Haldane.Model.Field
