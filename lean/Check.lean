import SpinTwoRing

/-! Inspect the physical statements, the two spectral inputs and all their axiom dependencies. -/

open Haldane Haldane.Model
open scoped Kronecker

/-- The exchange in the Hamiltonian really is J times the nearest-neighbour
spin dot product, including the closing bond. -/
example (J : ℝ) (n : ℕ) :
    coupledHamiltonian model J n = (J : ℂ) •
      ∑ i : Fin n, CertifiedGaps.bondOp i (finRotate n i) (∑ a : Fin 3, S a ⊗ₖ S a) := by
  rw [coupledHamiltonian, hamiltonian_sum]
  rfl

/-- The input and output use the fixed spin-two matrices. There are no
external spectrum, representation, ordering or iteration hypotheses. -/
example {J : ℝ} (hJ : 0 < J)
    (heat : Real.exp (-(23/4) * (296 * 4.761248216)) *
      CertifiedGaps.gibbsTrace (CertifiedGaps.ringHamiltonian exchange 296) (23/4) ≤ 4800)
    (lo296 : -1/4440 ≤ levels model 296 0 + 296*4.761248216)
    (hi4736 : levels model 4736 0 + 4736*4.761248216 ≤ 0) :
    J/120000 < sInf ((fun n => physicalLevels model J n 1 - physicalLevels model J n 0) ''
      {n : ℕ | 4 ≤ n ∧ Even n}) := by
  apply Haldane.Model.periodic_gap hJ _ lo296 hi4736
  rw [shiftedTrace_eq, model.partitionFunction_eq_gibbsTrace, hamiltonian_eq]
  simpa only [Nat.cast_ofNat, SpinTwo.K] using heat

/- The public interface uses the same shift, including in the matrix Gibbs
trace itself. Use a symbolic length here to avoid large finite instances. -/
open SpinTwoRing Matrix NormedSpace in
example (n : ℕ) (t : ℝ) :
    F n t = (trace (exp ((-(t:ℂ)) •
      (H 1 n + ((n:ℂ) * (4.761248216:ℝ)) • 1)))).re := rfl

example (n : ℕ) :
    SpinTwoRing.x n = SpinTwoRing.E 1 n 0 + n * 4.761248216 := rfl

#check SpinTwoRing.periodic_gap
#check SpinTwoRing.uniform_even
#check SpinTwoRing.even_liminf
#check SpinTwoRing.size_bounds
#check Haldane.Model.periodic_gap
#check Haldane.Model.uniform_full_gap
#check Haldane.Model.hamiltonian_sum
#check Haldane.Model.physical_order
#check Haldane.Model.spatial_spectrum
#check Haldane.Model.space_trace
#print axioms SpinTwoRing.periodic_gap
#print axioms Haldane.Model.periodic_gap
#print axioms Haldane.Model.uniform_full_gap
#print axioms Haldane.Model.hamiltonian_sum
#print axioms Haldane.Model.casimir
#print axioms Haldane.Model.comm_xy
#print axioms Haldane.Model.comm_yz
#print axioms Haldane.Model.comm_zx
#print axioms Haldane.Model.physical_order
#print axioms Haldane.Model.spatial_transfer_triple
#print axioms Haldane.Model.checkerboard_ranks
#print axioms Haldane.Model.timeTrace_limit
#print axioms Haldane.Model.spatial_spectrum
#print axioms Haldane.Model.space_trace
#print axioms Haldane.SpinTwo.gap_from_three_bounds
#print axioms Haldane.finite_to_infinite
#print axioms Haldane.Ready.advance
#print axioms Haldane.Cert.terminal_of_inputs
#print axioms SpinTwoRing.even_liminf
#print axioms SpinTwoRing.size_bounds
#print axioms Haldane.Model.spin_trial_bound
#print axioms SpinTwoRing.uniform_even
