import Haldane.Model.SpinPath
import Haldane.Model.SpinMarshall
import Haldane.Model.SpinPerron
import Haldane.Model.MinorReal

/-! Full support and strict Marshall positivity in every magnetic sector. -/
namespace Haldane.Model
open Matrix CertifiedGaps

variable {L : ℕ} {q : Fin (4*L+1)}

private theorem signed_entry (σ τ : Sector L q) :
    subSign σ.val * ((magneticBlock L q).map Complex.re) σ τ * subSign τ.val =
      ∑ j : Fin L, subSign σ.val *
        (bondOp j (finRotate L j) magneticExchange σ.val τ.val).re * subSign τ.val := by
  change subSign σ.val * (magneticHamiltonian L σ.val τ.val).re * subSign τ.val = _
  rw [magneticHamiltonian, ringHamiltonian, Matrix.sum_apply, Complex.re_sum,
    Finset.mul_sum, Finset.sum_mul]

theorem signed_nonpos (hL : 2 ≤ L) (he : Even L) (σ τ : Sector L q) (hne : σ ≠ τ) :
    subSign σ.val * ((magneticBlock L q).map Complex.re) σ τ * subSign τ.val ≤ 0 := by
  rw [signed_entry]
  exact Finset.sum_nonpos fun j _ => marshall_nonpos hL he _ _ (mt Subtype.ext hne) j

theorem edge_nonzero (hL : 2 ≤ L) (he : Even L) (σ τ : Sector L q) (hadj : Adj σ τ) :
    ((magneticBlock L q).map Complex.re) σ τ ≠ 0 := by
  obtain ⟨j,k,rfl,hoff,hm⟩ := hadj
  have hne : σ.val ≠ τ.val := by
    intro h
    rw [h] at hm
    omega
  have hn (i : Fin L) (_ : i ∈ Finset.univ) :=
    marshall_nonpos hL he σ.val τ.val hne i
  intro h
  have hz := signed_entry σ τ
  rw [h, mul_zero, zero_mul] at hz
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hn).mp hz.symm j (Finset.mem_univ _)
  exact (marshall_neg hL he σ.val τ.val j _ rfl hoff hm).ne hzero

theorem block_connected (hL : 2 ≤ L) (he : Even L)
    (P : Sector L q → Prop)
    (move : ∀ i j, ((magneticBlock L q).map Complex.re) i j ≠ 0 → P i → P j)
    (start : ∃ i, P i) : ∀ i, P i :=
  sector_connected hL q P (fun i j h => move i j (edge_nonzero hL he i j h)) start

theorem block_perron_nonzero (L : ℕ) (hL : 2 ≤ L) (he : Even L) (q : Fin (4*L+1))
    (v : Sector L q → ℝ) (hv : v ≠ 0)
    (hev : (magneticBlock L q).map Complex.re *ᵥ v = blockBottom L q • v) :
    ∀ i, v i ≠ 0 :=
  perron_nonzero (Minor.real_block_hermitian L q) (Minor.real_block_min L hL q _)
    (fun i => subSign i.val) (fun i => subSign_sq i.val)
    (signed_nonpos hL he) (block_connected hL he) v hv hev

theorem block_perron_positive (L : ℕ) (hL : 2 ≤ L) (he : Even L) (q : Fin (4*L+1)) :
    ∃ w : Sector L q → ℝ, (magneticBlock L q).map Complex.re *ᵥ w = blockBottom L q • w ∧
      ∀ i, 0 < subSign i.val * w i := by
  obtain ⟨i,hi⟩ := blockBottom_index L q
  have hA := Minor.real_block_hermitian L q
  refine perron_positive hA (Minor.real_block_min L hL q _)
    (fun i => subSign i.val) (fun i => subSign_sq i.val)
    (signed_nonpos hL he) (block_connected hL he) ⇑(hA.eigenvectorBasis i)
    ((WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)) ?_
  rw [hA.mulVec_eigenvectorBasis, Minor.real_block_eigenvalues L q hA, hi]

end Haldane.Model
