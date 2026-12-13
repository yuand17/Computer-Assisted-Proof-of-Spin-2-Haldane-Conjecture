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
    (heat : Real.exp (-8 * (224 * 4.76124821542906)) *
      CertifiedGaps.gibbsTrace (CertifiedGaps.ringHamiltonian exchange 224) 8 ≤ 67.3)
    (lo224 : -0.00132 ≤ levels model 224 0 + 224*4.76124821542906)
    (lo312 : -0.000261 ≤ levels model 312 0 + 312*4.76124821542906)
    (hi2496 : levels model 2496 0 + 2496*4.76124821542906 ≤ 0) :
    J/6200 < sInf ((fun n => physicalLevels model J n 1 - physicalLevels model J n 0) ''
      {n : ℕ | 4 ≤ n ∧ Even n}) := by
  apply Haldane.Model.periodic_gap hJ _ lo224 lo312 hi2496
  rw [shiftedTrace_eq, model.partitionFunction_eq_gibbsTrace, hamiltonian_eq]
  simpa only [Nat.cast_ofNat, SpinTwo.K] using heat

#check SpinTwoRing.periodic_gap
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
#print axioms Haldane.SpinTwo.gap_from_four_bounds
#print axioms Haldane.finite_to_infinite
#print axioms Haldane.tail_inf
