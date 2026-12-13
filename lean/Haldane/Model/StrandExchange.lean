import Haldane.Model.StrandPair
import Haldane.Model.MinorRaising
import Haldane.Model.MinorSignedBond
import Haldane.Model.SpinSymmetry

/-!
# Intertwining all sixteen strand exchanges on a bond

The two sums on a bond are sums over individual strands of different sites.
Their product expands into exactly sixteen ordered pairs. The symmetric
embedding transports each one-site sum to the corresponding spin-two
generator. The Marshall sign changes just the two transverse terms.
-/
noncomputable section
namespace Haldane.Model.Minor
open Haldane.Stable Matrix CertifiedGaps
open scoped Kronecker

variable {L : ℕ}

private theorem sum_product {M : Type} [Semiring M] (X Y : Fin 4 → M) :
    (∑ a, ∑ b, X a * Y b) = (∑ a, X a) * (∑ b, Y b) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem strand_bond_expand {i j : Fin L} (hij : i ≠ j) :
    (∑ z : Fin 4 × Fin 4, embedPair (i,z.1) (j,z.2) hPair) =
      (∑ a : Fin 4, bitZ (i,a)) * (∑ b : Fin 4, bitZ (j,b)) -
        (1/2:ℂ) • ((∑ a : Fin 4, bitPlus (i,a)) * (∑ b : Fin 4, bitMinus (j,b)) +
                   (∑ a : Fin 4, bitMinus (i,a)) * (∑ b : Fin 4, bitPlus (j,b))) := by
  have hne (a b : Fin 4) : (i,a) ≠ (j,b) := fun e ↦ hij (congrArg Prod.fst e)
  rw [Fintype.sum_prod_type]
  simp only [embedPair_exchange (hne _ _), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, sum_product]

private theorem product_intertwines
    {X Y : Matrix (Finset (Strands L)) (Finset (Strands L)) ℂ}
    {A B : Matrix (Fin L → Fin 5) (Fin L → Fin 5) ℂ}
    (hx : X * V L = V L * A) (hy : Y * V L = V L * B) :
    X * Y * V L = V L * (A * B) := by
  rw [Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]

/-- Restricting the sum of the sixteen signed exchanges on two sites gives
their signed spin-two exchange in the magnetic basis. -/
theorem strand_bond_intertwine {i j : Fin L} (hij : i ≠ j) :
    (∑ z : Fin 4 × Fin 4, embedPair (i,z.1) (j,z.2) hPair) * V L =
      V L * bondOp i j (magneticZ ⊗ₖ magneticZ -
        (1/2:ℂ) • (raising ⊗ₖ raisingᴴ + raisingᴴ ⊗ₖ raising)) := by
  rw [strand_bond_expand hij, bondOp_sub, bondOp_smul, bondOp_add,
    site_bond hij, site_bond hij, site_bond hij,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add,
    product_intertwines (z_intertwines i) (z_intertwines j),
    product_intertwines (plus_intertwines i) (minus_intertwines j),
    product_intertwines (minus_intertwines i) (plus_intertwines j)]

/-- Periodic signed spin-two Hamiltonian as the restriction of a sum of
two-strand interactions, including the last-to-first bond. -/
theorem signedH_intertwine (hL : 2 ≤ L) (he : Even L) :
    (∑ z : Fin L × Fin 4 × Fin 4,
      embedPair (z.1,z.2.1) (finRotate L z.1,z.2.2) hPair) * V L =
      V L * signedHamiltonian L := by
  rw [Fintype.sum_prod_type, signedHamiltonian_eq hL he, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  dsimp only
  exact strand_bond_intertwine (ne_finRotate hL i)

end Haldane.Model.Minor
