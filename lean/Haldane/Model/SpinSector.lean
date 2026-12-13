import Haldane.Model.SpinCharge

/-!
# Eigenvectors and nonempty charge sectors

Restriction and extension by zero intertwine the charge blocks with the
full Hamiltonian. Restriction need not preserve nonzeroness, whereas
extension by zero does. Every occupation between 0 and 4L is realized.
-/

noncomputable section
namespace Haldane.Model
open Matrix

def zeroCharge (L : ℕ) : Fin (4*L+1) := ⟨2*L, by omega⟩
def oneCharge (L : ℕ) (hL : 2 ≤ L) : Fin (4*L+1) := ⟨2*L+1, by omega⟩

private theorem realize_letters (L n : ℕ) (h : n ≤ 4*L) :
    ∃ σ : Fin L → Fin 5, (∑ i, (σ i).val) = n := by
  induction L generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact ⟨fun _ => 0, by simp⟩
  | succ L ih =>
    obtain ⟨σ, hσ⟩ := ih (n - 4) (by omega)
    let a : Fin 5 := ⟨min n 4, by omega⟩
    refine ⟨Fin.cons a σ, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hσ, a]
    omega

theorem sector_nonempty (L : ℕ) (q : Fin (4*L+1)) : Nonempty (Sector L q) := by
  obtain ⟨σ,hσ⟩ := realize_letters L q.val (Nat.le_of_lt_succ q.isLt)
  exact ⟨⟨σ, Fin.ext hσ⟩⟩

theorem zeroCharge_nonempty (L : ℕ) : Nonempty (Sector L (zeroCharge L)) :=
  sector_nonempty L _

theorem oneCharge_nonempty (L : ℕ) (hL : 2 ≤ L) : Nonempty (Sector L (oneCharge L hL)) :=
  sector_nonempty L _

variable {L : ℕ} {q : Fin (4*L+1)}

/-- Restriction to a block commutes with applying the ring Hamiltonian. -/
theorem restrict_action (hL : 2 ≤ L) (w : (Fin L → Fin 5) → ℂ) (σ : Sector L q) :
    (magneticHamiltonian L *ᵥ w) σ.val =
      (magneticBlock L q *ᵥ (fun τ : Sector L q => w τ.val)) σ := by
  simp only [Matrix.mulVec, dotProduct, magneticBlock, blockAt, submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun τ => occupation τ = q)
    (fun τ => magneticHamiltonian L σ.val τ * w τ)]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun τ _ => ?_)
  have h : occupation σ.val ≠ occupation τ.val := by
    rw [σ.property]
    exact Ne.symm τ.property
  rw [magneticHamiltonian_off hL _ _ h, zero_mul]

theorem restrict_sector (hL : 2 ≤ L) {q : Fin (4*L+1)} {e : ℝ} (w : (Fin L → Fin 5) → ℂ)
    (he : magneticHamiltonian L *ᵥ w = (e : ℂ) • w) :
    magneticBlock L q *ᵥ (fun σ : Sector L q => w σ.val) =
      (e : ℂ) • (fun σ : Sector L q => w σ.val) := by
  funext σ
  rw [← restrict_action hL, he]
  rfl

/-- Canonical inclusion of a block into the space of all configurations. -/
def extendSector (v : Sector L q → ℂ) (σ : Fin L → Fin 5) : ℂ :=
  if h : occupation σ = q then v ⟨σ,h⟩ else 0

theorem extendSector_on (v : Sector L q → ℂ) (σ : Sector L q) :
    extendSector v σ.val = v σ := by
  simp [extendSector, σ.property]

theorem extendSector_off (v : Sector L q → ℂ) (σ : Fin L → Fin 5) (h : occupation σ ≠ q) :
    extendSector v σ = 0 := by simp [extendSector, h]

theorem extend_action (hL : 2 ≤ L) (v : Sector L q → ℂ) :
    magneticHamiltonian L *ᵥ extendSector v = extendSector (magneticBlock L q *ᵥ v) := by
  funext σ
  by_cases h : occupation σ = q
  · let s : Sector L q := ⟨σ,h⟩
    change (magneticHamiltonian L *ᵥ extendSector v) s.val =
      extendSector (magneticBlock L q *ᵥ v) s.val
    rw [restrict_action hL, extendSector_on]
    simp only [extendSector_on]
  · rw [extendSector_off _ _ h]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : occupation τ = q
    · have ht : occupation σ ≠ occupation τ := hτ.symm ▸ h
      rw [magneticHamiltonian_off hL _ _ ht, zero_mul]
    · rw [extendSector_off _ _ hτ, mul_zero]

theorem lift_sector (hL : 2 ≤ L) {q : Fin (4*L+1)} {e : ℝ} (v : Sector L q → ℂ) (hv : v ≠ 0)
    (he : magneticBlock L q *ᵥ v = (e : ℂ) • v) :
    ∃ w : (Fin L → Fin 5) → ℂ, w ≠ 0 ∧ magneticHamiltonian L *ᵥ w = (e : ℂ) • w ∧
      (∀ σ, occupation σ ≠ q → w σ = 0) := by
  refine ⟨extendSector v, ?_, ?_, extendSector_off v⟩
  · intro h
    apply hv
    funext σ
    rw [← extendSector_on v σ, h]
    rfl
  · rw [extend_action hL, he]
    funext σ
    simp only [extendSector, Pi.smul_apply]
    split <;> simp

end Haldane.Model
