import Haldane.Model.TimeGate

/-!
# Spin generators under turning a heat gate

On a signed bond the raising generator has opposite signs at the two ends.
The longitudinal generator has equal signs. Turning the gate into the
spatial direction transposes the actions at two legs and complements
their magnetic indices. The two actions have exactly the required signs
after this change, so both commutation identities persist.
-/

noncomputable section
namespace Haldane.Model
open Matrix
open scoped Kronecker

private abbrev SiteR := Matrix (Fin 5) (Fin 5) ℝ
private abbrev PairR := Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ
private abbrev SiteC := Matrix (Fin 5) (Fin 5) ℂ

def pairRaising : PairR := realRaise ⊗ₖ (1 : SiteR) - (1 : SiteR) ⊗ₖ realRaise
def pairZ : PairR := realZ ⊗ₖ (1 : SiteR) + (1 : SiteR) ⊗ₖ realZ

def pairRaisingC := raising ⊗ₖ (1 : SiteC) - (1 : SiteC) ⊗ₖ raising
def pairZC := magneticZ ⊗ₖ (1 : SiteC) + (1 : SiteC) ⊗ₖ magneticZ

private def act (A : SiteR) (r : ℝ) : PairR := A ⊗ₖ (1 : SiteR) + r • ((1 : SiteR) ⊗ₖ A)

private theorem act_left (A : SiteR) (r : ℝ) (G : PairR) (a b c d : Fin 5) :
    (act A r * G) (a,b) (c,d) =
      (∑ i, A a i * G (i,b) (c,d)) + r * ∑ i, A b i * G (a,i) (c,d) := by
  rw [act, Matrix.add_mul, Matrix.smul_mul]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]

private theorem act_right (A : SiteR) (r : ℝ) (G : PairR) (a b c d : Fin 5) :
    (G * act A r) (a,b) (c,d) =
      (∑ i, G (a,b) (i,d) * A i c) + r * ∑ i, G (a,b) (c,i) * A i d := by
  rw [act, Matrix.mul_add, Matrix.mul_smul]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]

private theorem act_turn (A : SiteR) (r : ℝ) (hr : r*r = 1)
    (hf : ∀ a b : Fin 5, A a.rev b.rev = -r * A b a)
    (G : PairR) (hc : Commute (act A r) G) : Commute (act A r) (turnGate G) := by
  show act A r * turnGate G = turnGate G * act A r
  ext ⟨a,x⟩ ⟨y,d⟩
  obtain ⟨c,rfl⟩ := Fin.rev_involutive.surjective x
  obtain ⟨b,rfl⟩ := Fin.rev_involutive.surjective y
  have he : (act A r * G) (a,b) (c,d) = (G * act A r) (a,b) (c,d) :=
    congrArg (fun M : PairR => M (a,b) (c,d)) hc.eq
  rw [act_left, act_right] at he
  have h₁ : (∑ i : Fin 5, A c.rev i * G (a,b) (i.rev,d)) =
      -r * ∑ i, G (a,b) (i,d) * A i c := by
    rw [← Equiv.sum_comp Fin.revPerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.revPerm_apply, hf, Fin.rev_rev]
    ring
  have h₂ : (∑ i : Fin 5, G (a,i.rev) (c,d) * A i b.rev) =
      -r * ∑ i, A b i * G (a,i) (c,d) := by
    rw [← Equiv.sum_comp Fin.revPerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.revPerm_apply, hf, Fin.rev_rev]
    ring
  rw [act_left, act_right]
  simp only [turnGate, of_apply, Fin.rev_rev]
  rw [h₁, h₂, ← mul_assoc r (-r), mul_neg, hr]
  linarith only [he]

private theorem comm_z_raise : realZ * realRaise - realRaise * realZ = realRaise := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [realZ, realRaise, magneticZ, raising, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem comm_z_lower : realZ * realRaiseᵀ - realRaiseᵀ * realZ = -realRaiseᵀ := by
  have h := congrArg Matrix.transpose comm_z_raise
  have hz : realZᵀ = realZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realZ, magneticZ]
  rw [transpose_sub, transpose_mul, transpose_mul, hz] at h
  rw [← neg_sub, h]

private theorem comm_raise_lower : realRaise * realRaiseᵀ - realRaiseᵀ * realRaise =
    (2 : ℝ) • realZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [realZ, realRaise, magneticZ, raising, Matrix.mul_apply,
      Fin.sum_univ_succ, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 6)]

private def deriv (A : SiteR) (r : ℝ) (B C : SiteR) :=
    (A*B-B*A) ⊗ₖ C + r • (B ⊗ₖ (A*C-C*A))

private theorem act_comm (A : SiteR) (r : ℝ) (B C : SiteR) :
    act A r * (B ⊗ₖ C) - (B ⊗ₖ C) * act A r = deriv A r B C := by
  simp only [act, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [deriv, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    kroneckerMap_apply]
  ring

private theorem act_exchange (A : SiteR) (r : ℝ) :
    act A r * signedExchange - signedExchange * act A r =
      deriv A r realZ realZ - (1/2 : ℝ) •
        (deriv A r realRaise realRaiseᵀ + deriv A r realRaiseᵀ realRaise) := by
  simp only [← act_comm, signedExchange, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add, smul_sub]
  abel

private theorem act_raise_exchange : Commute (act realRaise (-1)) signedExchange := by
  have hr : realRaise * realZ - realZ * realRaise = -realRaise :=
    by rw [← neg_sub, comm_z_raise]
  apply sub_eq_zero.mp
  rw [act_exchange]
  simp only [deriv, hr, comm_raise_lower, sub_self]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    kroneckerMap_apply, Matrix.neg_apply, Matrix.zero_apply]
  ring

private theorem act_z_exchange : Commute (act realZ 1) signedExchange := by
  apply sub_eq_zero.mp
  rw [act_exchange]
  simp only [deriv, comm_z_raise, comm_z_lower, sub_self]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    kroneckerMap_apply, Matrix.neg_apply, Matrix.zero_apply]
  ring

theorem timeGate_commute_raising (τ : ℝ) : Commute pairRaising (timeGate τ) := by
  simpa only [act, neg_smul, one_smul, ← sub_eq_add_neg, pairRaising, timeGate] using
    (act_raise_exchange.smul_right (-τ)).exp_right

theorem timeGate_commute_z (τ : ℝ) : Commute pairZ (timeGate τ) := by
  simpa only [act, one_smul, pairZ, timeGate] using (act_z_exchange.smul_right (-τ)).exp_right

theorem turnGate_commute_raising (τ : ℝ) : Commute pairRaising (turnGate (timeGate τ)) := by
  have hf (i j : Fin 5) : realRaise i.rev j.rev = -(-1 : ℝ) * realRaise j i := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.rev, realRaise, raising]
  simpa only [act, neg_smul, one_smul, ← sub_eq_add_neg, pairRaising, timeGate] using
    act_turn realRaise (-1) (by norm_num) hf _ (act_raise_exchange.smul_right (-τ)).exp_right

theorem turnGate_commute_z (τ : ℝ) : Commute pairZ (turnGate (timeGate τ)) := by
  have hf (i j : Fin 5) : realZ i.rev j.rev = -(1 : ℝ) * realZ j i := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.rev, realZ, magneticZ]
  simpa only [act, one_smul, pairZ, timeGate] using
    act_turn realZ 1 (by norm_num) hf _ (act_z_exchange.smul_right (-τ)).exp_right

private theorem cast_raise (i j : Fin 5) : (realRaise i j : ℂ) = raising i j := by
  fin_cases i <;> fin_cases j <;> simp [realRaise, raising]

private theorem cast_z (i j : Fin 5) : (realZ i j : ℂ) = magneticZ i j := by
  fin_cases i <;> fin_cases j <;> simp [realZ, magneticZ]

theorem pairRaising_cast : pairRaising.map Complex.ofReal = pairRaisingC := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [pairRaising, pairRaisingC, Matrix.one_apply, apply_ite Complex.ofReal, cast_raise]

theorem pairZ_cast : pairZ.map Complex.ofReal = pairZC := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [pairZ, pairZC, Matrix.one_apply, apply_ite Complex.ofReal, cast_z]

theorem turnGate_commute_raisingC (τ : ℝ) :
    Commute pairRaisingC ((turnGate (timeGate τ)).map Complex.ofReal) := by
  rw [← pairRaising_cast]
  exact (turnGate_commute_raising τ).map Complex.ofRealHom.mapMatrix

theorem turnGate_commute_zC (τ : ℝ) :
    Commute pairZC ((turnGate (timeGate τ)).map Complex.ofReal) := by
  rw [← pairZ_cast]
  exact (turnGate_commute_z τ).map Complex.ofRealHom.mapMatrix

end Haldane.Model
