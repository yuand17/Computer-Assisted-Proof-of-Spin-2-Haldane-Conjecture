import Haldane.Model.FieldBasis
import Haldane.Model.FieldInternal
import Haldane.Model.FieldSplit

/-! Cutting at a nonzero field and its opposite gives two trials of the
same norm. The interior energies average exactly, and both cuts use the
same pair of positive factors of the coefficient matrix. -/
noncomputable section
namespace Haldane.Model.Field
open Matrix CertifiedGaps

variable {n k : ℕ} (σ : Fin k ⊕ Fin k ≃ Fin n)

private def part (i j : Fin k) (a : Fin 3) (b : ℝ) : Mat k :=
  siteOp i (S a) + siteOp j (S a) - ((if a = 2 then b else 0 : ℝ) : ℂ) • 1

private theorem herm_part (i j : Fin k) (a : Fin 3) (b : ℝ) :
    (part i j a b).IsHermitian := by
  unfold part IsHermitian
  rw [conjTranspose_sub, conjTranspose_add, (siteOp_isHermitian i (S_isHermitian _)).eq,
    (siteOp_isHermitian j (S_isHermitian _)).eq, conjTranspose_smul, conjTranspose_one]
  simp

private theorem seg_l (i j : Fin k) (b : ℝ) (v : State n) :
    segment (σ (.inl i)) (σ (.inl j)) b v =
      ∑ a, hs2 (part i j a b * coeff σ v) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_weight σ, coeff_step, coeff_l, coeff_l, part, sub_mul, add_mul,
    Matrix.smul_mul, Matrix.one_mul]

private theorem seg_r (i j : Fin k) (b : ℝ) (v : State n) :
    segment (σ (.inr j)) (σ (.inr i)) b v =
      ∑ a, hs2 (coeff σ v * part i j a (-b)) := by
  rw [segment_swap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_weight σ, coeff_step, coeff_r, coeff_r, ← hs2_neg (coeff σ v * _),
    part, mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_one]
  split <;> simp [sub_eq_add_neg] <;> congr 1 <;> abel

private theorem copy_l (v : State n) {P : Mat k} (hP : P.IsHermitian)
    (hp : P * P = coeff σ v * (coeff σ v)ᴴ) (i j : Fin k) (b : ℝ) :
    segment (σ (.inl i)) (σ (.inl j)) b (vector σ P) +
      segment (σ (.inr j)) (σ (.inr i)) (-b) (vector σ P) =
      2 * segment (σ (.inl i)) (σ (.inl j)) b v := by
  rw [seg_l,seg_r,seg_l,neg_neg, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨h,h'⟩ := int_left hP hp _ (herm_part i j a b)
  rw [coeff_vector,h,h',two_mul]

private theorem copy_r (v : State n) {Q : Mat k} (hQ : Q.IsHermitian)
    (hq : Q * Q = (coeff σ v)ᴴ * coeff σ v) (i j : Fin k) (b : ℝ) :
    segment (σ (.inl i)) (σ (.inl j)) (-b) (vector σ Q) +
      segment (σ (.inr j)) (σ (.inr i)) b (vector σ Q) =
      2 * segment (σ (.inr j)) (σ (.inr i)) b v := by
  rw [seg_l,seg_r,seg_r, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨h,h'⟩ := int_right hQ hq _ (herm_part i j a (-b))
  rw [coeff_vector,h,h',two_mul]

private theorem cut_seg (v : State n) {P Q : Mat k}
    (h : ∀ L : Mat k, L.IsHermitian → ∀ b : ℝ,
      hs2 (L * P - P * L) + hs2 (L * Q - Q * L) ≤
        2 * hs2 (L * coeff σ v - coeff σ v * L - (b:ℂ) • coeff σ v))
    (i : Fin k) (b : ℝ) :
    segment (σ (.inl i)) (σ (.inr i)) 0 (vector σ P) +
      segment (σ (.inl i)) (σ (.inr i)) 0 (vector σ Q) ≤
      2 * segment (σ (.inl i)) (σ (.inr i)) b v := by
  rw [segment_cross, segment_cross, segment_cross, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [coeff_vector, ite_self, Complex.ofReal_zero, zero_smul, sub_zero]
  exact h _ (siteOp_isHermitian i (S_isHermitian a)) _

theorem reflect {n : ℕ} (hn : RingSize n) (b : Fin n → ℝ) (v : State n) (hb : b ≠ 0)
    (_ : 0 < weight v) :
    ∃ f g : Fin n → ℝ, ∃ x y : State n, weight x = weight v ∧ weight y = weight v ∧
      charge f + charge g ≤ 2 * (charge b - 1) ∧ cost f x + cost g y ≤ 2 * cost b v := by
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! hh
    exact hb (funext hh)
  obtain ⟨k,hk⟩ : ∃ k, n = 2*(k+1) := by
    obtain ⟨l,hl⟩ := hn.2
    have := hn.1
    exact ⟨l-1, by omega⟩
  obtain ⟨σ, hσ, h0, hend, hl, hr⟩ := split_sites n k hk i
  obtain ⟨f,g,hfg,f0,g0,fe,ge,fl,fr,gl,gr⟩ := copy_fields σ b (by rwa [hσ])
  obtain ⟨P,Q,hP,hQ,hp,hq,hcut⟩ := cut (coeff σ v)
  refine ⟨f,g,vector σ P,vector σ Q, ?_, ?_,hfg,?_⟩
  · rw [vector_weight, hs2_eq_of_square hP hp, coeff_weight σ]
  · rw [vector_weight, hs2_eq_of_square' hQ hq, coeff_weight σ]
  have cf : ∀ u : Fin n → ℝ, ∀ w : State n, cost u w =
      segment (σ (.inl 0)) (σ (.inr 0)) (u (σ (.inr 0))) w +
      segment (σ (.inl (Fin.last k))) (σ (.inr (Fin.last k))) (u (σ (.inl (Fin.last k)))) w +
      ∑ j : Fin k, (segment (σ (.inl j.castSucc)) (σ (.inl j.succ)) (u (σ (.inl j.castSucc))) w +
                    segment (σ (.inr j.succ)) (σ (.inr j.castSucc)) (u (σ (.inr j.succ))) w) := by
    intro u w
    rw [cost, sum_sides σ, h0, hend, segment_swap (σ (.inr 0)), Finset.sum_add_distrib]
    simp only [hl, hr, add_assoc]
  rw [cf,cf,cf,f0,g0,fe,ge]
  simp_rw [fl,fr,gl,gr,copy_l σ v hP hp,copy_r σ v hQ hq]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  have first := cut_seg σ v hcut 0 (b (σ (.inr 0)))
  have last := cut_seg σ v hcut (Fin.last k) (b (σ (.inl (Fin.last k))))
  linarith only [first,last]

end Haldane.Model.Field
