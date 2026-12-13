import Haldane.Model.TimeLocal
import Haldane.Model.MinorSignedBond
import Haldane.Model.StableLayerIndex
import CertifiedGaps.Transfer.ProductLimit

/-!
# Checkerboard convergence for the physical spin-two ring

At zero time a layer is the identity. Differentiating one of its local gates
leaves Kronecker deltas at every site outside that bond. Thus the derivative
of the even-odd product is the negative signed Hamiltonian. The product limit
then gives the heat trace, which is unchanged by the two basis changes.
-/

noncomputable section
namespace Haldane.Model
open CertifiedGaps Matrix NormedSpace Filter Topology Minor
open scoped Kronecker
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private abbrev timeBonds (n : ℕ) (b : Bool) :=
  Finset.univ.filter fun j : Fin n => decide (Odd j.val) = b

private abbrev PairMat := Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ

variable {n : ℕ}

private theorem time_cover (hn : Even n) (b : Bool) (i : Fin n) :
    ∃ j ∈ timeBonds n b, i = j ∨ i = finRotate n j := by
  by_cases hi : decide (Odd i.val) = b
  · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, .inl rfl⟩
  · refine ⟨(finRotate n).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      .inr (Equiv.apply_symm_apply _ _).symm⟩
    rw [Stable.parity_prev hn]
    exact (Bool.eq_not_iff.mpr (Ne.symm hi)).symm

private theorem time_disjoint (hn : Even n) {b : Bool} {i j : Fin n}
    (hi : i ∈ timeBonds n b) (hj : j ∈ timeBonds n b) :
    i ≠ finRotate n j := by
  have he := (Finset.mem_filter.mp hi).2
  have hf := (Finset.mem_filter.mp hj).2
  intro h
  rw [h, Stable.parity_flip hn, hf] at he
  cases b <;> contradiction

private theorem timeLayer_one (hn : Even n) (b : Bool) :
    timeLayer (1 : PairMat) n b = 1 := by
  ext σ τ : 1
  rw [timeLayer, Matrix.of_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst τ
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    obtain ⟨j, hj, e⟩ := time_cover hn b i
    apply Finset.prod_eq_zero hj
    apply Matrix.one_apply_ne
    intro hpair
    rcases e with rfl | rfl
    · exact hi (congrArg Prod.fst hpair)
    · exact hi (congrArg Prod.snd hpair)

private theorem timeLayer_erase (hn : Even n) {b : Bool} {j : Fin n}
    (hj : j ∈ timeBonds n b) (σ τ : Fin n → Fin 5) (A : PairMat) :
    (∏ k ∈ (timeBonds n b).erase j, (1 : PairMat) (σ k, σ (finRotate n k))
      (τ k, τ (finRotate n k))) • A (σ j, σ (finRotate n j)) (τ j, τ (finRotate n j)) =
    bondOp j (finRotate n j) A σ τ := by
  rw [bondOp, Matrix.of_apply]
  split
  · next hoff =>
    suffices ho : (∏ k ∈ (timeBonds n b).erase j,
        (1 : PairMat) (σ k, σ (finRotate n k)) (τ k, τ (finRotate n k))) = 1 by
      rw [ho, one_smul]
    refine Finset.prod_eq_one fun k hk => ?_
    obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
    rw [hoff k hkj (time_disjoint hn hk' hj),
      hoff _ (time_disjoint hn hj hk').symm ((finRotate n).injective.ne hkj)]
    exact Matrix.one_apply_eq _
  · next hoff =>
    push Not at hoff
    obtain ⟨i, hij, hij', hi⟩ := hoff
    obtain ⟨k, hk, e⟩ := time_cover hn b i
    have hkj : k ≠ j := by
      rintro rfl
      exact e.elim hij hij'
    have hpair : (σ k, σ (finRotate n k)) ≠ (τ k, τ (finRotate n k)) := by
      intro he
      rcases e with rfl | rfl
      · exact hi (congrArg Prod.fst he)
      · exact hi (congrArg Prod.snd he)
    suffices hz : (∏ l ∈ (timeBonds n b).erase j,
        (1 : PairMat) (σ l, σ (finRotate n l)) (τ l, τ (finRotate n l))) = 0 by
      rw [hz, zero_smul]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, hk⟩)
      (Matrix.one_apply_ne hpair)

private theorem matrix_derivative_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ℂ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} :
    HasDerivAt f A 0 ↔ ∀ i j, HasDerivAt (fun z => f z i j) (A i j) 0 := by
  have h := hasDerivAt_iff_tendsto_slope_zero (f := f) (f' := A) (x := 0)
  refine h.trans ?_
  simp only [hasDerivAt_iff_tendsto_slope_zero]
  have h₁ := tendsto_pi_nhds (ι := ι) (A := fun _ => ι → ℂ)
    (f := fun t : ℂ => fun i j : ι => t⁻¹ • (f (0 + t) i j - f 0 i j))
    (g := fun i j => A i j) (u := 𝓝[≠] 0)
  refine h₁.trans ?_
  exact forall_congr' fun i => tendsto_pi_nhds (ι := ι) (A := fun _ => ℂ)
    (f := fun t : ℂ => fun j : ι => t⁻¹ • (f (0 + t) i j - f 0 i j))
    (g := fun j => A i j) (u := 𝓝[≠] 0)

private theorem timeLayer_deriv (hn : Even n) (b : Bool) (A : PairMat) :
    HasDerivAt (fun z : ℂ => timeLayer (exp (z • A)) n b)
      (∑ j ∈ timeBonds n b, bondOp j (finRotate n j) A) 0 := by
  have h : HasDerivAt (fun z : ℂ => exp (z • A)) A 0 := by
    have hs := hasDerivAt_exp_smul_const (𝕂 := ℂ) A 0
    rw [zero_smul, exp_zero, Matrix.one_mul] at hs
    exact hs
  apply matrix_derivative_iff.mpr
  intro σ τ
  have hd := HasDerivAt.fun_finsetProd (u := timeBonds n b)
    (f := fun j z => exp (z • A) (σ j, σ (finRotate n j)) (τ j, τ (finRotate n j)))
    (f' := fun j => A (σ j, σ (finRotate n j)) (τ j, τ (finRotate n j)))
    (fun j _ => matrix_derivative_iff.mp h _ _)
  simp only [zero_smul, exp_zero] at hd
  rw [Matrix.sum_apply, ← Finset.sum_congr (s₂ := timeBonds n b) rfl
    (fun _ hj => timeLayer_erase hn hj σ τ A)]
  exact hd

private def checkerTime (n : ℕ) (z : ℂ) :=
  let G := exp (z • (-signedExchange.map Complex.ofReal))
  timeLayer G n false * timeLayer G n true

private theorem checkerTime_zero (hn : Even n) : checkerTime n 0 = 1 := by
  simp only [checkerTime, zero_smul, exp_zero, timeLayer_one hn, Matrix.one_mul]

private theorem checkerTime_deriv (hL : 2 ≤ n) (hn : Even n) :
    HasDerivAt (checkerTime n) (-signedHamiltonian n) 0 := by
  let A := -(signedExchange.map Complex.ofReal)
  have hd := (timeLayer_deriv hn false A).fun_mul (timeLayer_deriv hn true A)
  rw [zero_smul, exp_zero, timeLayer_one hn, timeLayer_one hn, Matrix.mul_one,
    Matrix.one_mul] at hd
  have he : timeBonds n true =
      Finset.univ.filter (fun j : Fin n => ¬decide (Odd j.val) = false) := by
    ext j
    simp [timeBonds]
  rw [he, timeBonds, Finset.sum_filter_add_sum_filter_not] at hd
  rw [signedHamiltonian_eq hL hn, ← signedExchange_cast]
  simp only [A, bondOp_neg, Finset.sum_neg_distrib] at hd
  exact hd

private theorem checkerTime_converges (hL : 2 ≤ n) (hn : Even n) (t : ℝ) :
    Tendsto (fun p : ℕ => checkerTime n ((t/p : ℝ) : ℂ) ^ p) atTop
      (𝓝 (exp ((-(t:ℂ)) • signedHamiltonian n))) := by
  let _ : NormedRing (Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedAlgebra ℚ (Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ) := Matrix.linftyOpNormedAlgebra
  have h₂ := (checkerTime_deriv hL hn).scomp_of_eq (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).mul_const (t : ℂ)) (by simp)
  have h := tendsto_pow_of_hasDerivAt (𝔸 := Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ)
    (g := fun z : ℂ => checkerTime n (z * t)) (A := (-(t : ℂ)) • signedHamiltonian n)
    (by rw [zero_mul, checkerTime_zero hn])
    (by simpa [Function.comp_def, smul_neg, neg_smul] using h₂)
  refine h.congr fun p => ?_
  push_cast
  rw [div_eq_inv_mul]

private theorem timeTrace_eq (n p : ℕ) (t : ℝ) :
    (trace (checkerTime n ((t/p : ℝ) : ℂ) ^ p)).re = timeTrace n p t := by
  have h : checkerTime n ((t/p : ℝ) : ℂ) =
      timeLayer (timeGateC (t/p)) n false * timeLayer (timeGateC (t/p)) n true := by
    simp only [checkerTime, timeGateC_eq_exp, signedExchange_cast, smul_neg, neg_smul]
  rw [h]
  change (timeTraceC n p t).re = _
  rw [← timeTrace_cast, Complex.ofReal_re]

private theorem signed_gibbs (hL : 2 ≤ n) (t : ℝ) :
    (trace (exp ((-(t:ℂ)) • signedHamiltonian n))).re = model.partitionFunction n t := by
  rw [signed_heat, trace_mul_cycle, sign_involution, Matrix.one_mul]
  exact magnetic_gibbs (by omega) t

/-- Positive checkerboard depths converge at each fixed even length, including length two.
At length two the two layers contain the two orientations of the same geometric bond. -/
theorem timeTrace_limit (t : ℝ) (_ht : 0 < t) (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun p : ℕ => timeTrace (2*m) (p+1) t) atTop
      (nhds (model.partitionFunction (2*m) t)) := by
  have hL : 2 ≤ 2*m := by omega
  have hc : Continuous fun A : Matrix (Fin (2*m) → Fin 5) (Fin (2*m) → Fin 5) ℂ =>
      (trace A).re := Complex.continuous_re.comp (continuous_id.matrix_trace)
  have h := (hc.tendsto _).comp (checkerTime_converges hL (even_two_mul m) t)
  simpa only [Function.comp_def, timeTrace_eq, signed_gibbs hL] using
    h.comp (tendsto_add_atTop_nat 1)

end Haldane.Model
