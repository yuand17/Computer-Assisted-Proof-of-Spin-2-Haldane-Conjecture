import CertifiedGaps.Ring.Hamiltonian

/-! The two readings of a checkerboard of spin-two gates.
Parity false selects the even bonds and true the odd bonds. The temporal
pair read along the ring is ordered as (j, j-1). -/
noncomputable section
namespace Haldane.Model
open Matrix

variable {𝕜 : Type*} [CommSemiring 𝕜]

def timeLayer (G : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) 𝕜)
    (n : ℕ) (oddLayer : Bool) : Matrix (Fin n → Fin 5) (Fin n → Fin 5) 𝕜 :=
  of fun x y => ∏ i ∈ Finset.univ.filter (fun i : Fin n => decide (Odd i.val) = oddLayer),
    G (x i, x (finRotate n i)) (y i, y (finRotate n i))

omit [CommSemiring 𝕜] in
def turnGate (G : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) 𝕜) :
    Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) 𝕜 :=
  of fun x y => G (x.1, Fin.rev y.1) (Fin.rev x.2, y.2)

def spaceLayer (R : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) 𝕜)
    (n : ℕ) (oddLayer : Bool) : Matrix (Fin n → Fin 5) (Fin n → Fin 5) 𝕜 :=
  of fun x y => ∏ i ∈ Finset.univ.filter (fun i : Fin n => decide (Odd i.val) = oddLayer),
    R (x i, x ((finRotate n).symm i)) (y i, y ((finRotate n).symm i))

omit [CommSemiring 𝕜] in
theorem turnGate_apply (G : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) 𝕜)
    (a b c d : Fin 5) : turnGate G (a, Fin.rev c) (Fin.rev b, d) = G (a,b) (c,d) := by
  simp [turnGate]

end Haldane.Model
