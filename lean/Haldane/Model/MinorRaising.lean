import Haldane.Model.MinorBits

/-!
# Spin generators on the symmetric four-strand subspace

At a site occupied by a strands the raising action has a parents and
the lowering action has 4-a. Multiplying by the amplitudes of the
normalized fibers produces the physical magnetic-basis matrices.
-/
noncomputable section
namespace Haldane.Model.Minor
open Matrix CertifiedGaps

variable {L : ℕ}

private def weight (a : Fin 5) : ℂ :=
  (Real.sqrt (Nat.choose 4 a.val : ℝ) : ℂ)⁻¹

private def normConfig (σ : Fin L → Fin 5) : ℂ := ∏ i, weight (σ i)

private theorem normalize_config (s : Finset (Strands L)) :
    (normalize s : ℂ) = normConfig (project s) := by
  simp [normalize, normConfig, weight]

private theorem apply_config (s : Finset (Strands L)) (σ : Fin L → Fin 5) :
    V L s σ = if project s = σ then normConfig σ else 0 := by
  rw [V_apply, normalize_config]
  split <;> simp_all

private theorem bitPlus_V (p : Strands L) (s : Finset (Strands L)) (σ : Fin L → Fin 5) :
    (bitPlus p * V L) s σ = if p ∈ s then V L (s.erase p) σ else 0 := by
  by_cases h : p ∈ s <;> simp [Matrix.mul_apply, bitPlus, h]

private theorem bitMinus_V (p : Strands L) (s : Finset (Strands L)) (σ : Fin L → Fin 5) :
    (bitMinus p * V L) s σ = if p ∉ s then V L (insert p s) σ else 0 := by
  have h (t : Finset (Strands L)) :
      (p ∈ t ∧ s = t.erase p) ↔ (p ∉ s ∧ t = insert p s) := by
    constructor
    · rintro ⟨hp,rfl⟩
      exact ⟨Finset.notMem_erase _ _, (Finset.insert_erase hp).symm⟩
    · rintro ⟨hp,rfl⟩
      exact ⟨Finset.mem_insert_self _ _, (Finset.erase_insert hp).symm⟩
  by_cases e : p ∈ s <;> simp [bitMinus, bitPlus, Matrix.mul_apply, h, e]

private theorem erase_condition {s : Finset (Strands L)} {j : Fin L} {a : Fin 4}
    (h : (j,a) ∈ s) (σ : Fin L → Fin 5) :
    project (s.erase (j,a)) = σ ↔
    (∀ i, i ≠ j → project s i = σ i) ∧ (project s j).val = (σ j).val + 1 := by
  have off (i : Fin L) (hi : i ≠ j) : project (s.erase (j,a)) i = project s i := by
    apply Fin.ext
    have hs : siteSet (s.erase (j,a)) i = siteSet s i := by ext; simp [hi]
    simp [project, hs]
  have hs : siteSet (s.erase (j,a)) j = (siteSet s j).erase a := by ext; simp
  have hj : (project (s.erase (j,a)) j).val + 1 = (project s j).val := by
    simp only [project, hs]
    exact Finset.card_erase_add_one ((mem_siteSet _ _ _).mpr h)
  constructor
  · rintro rfl
    exact ⟨fun i hi => (off i hi).symm, hj.symm⟩
  · rintro ⟨hn,he⟩
    funext i
    by_cases hi : i = j
    · subst i
      exact Fin.ext (Nat.add_right_cancel (hj.trans he))
    · exact (off i hi).trans (hn i hi)

private theorem insert_condition {s : Finset (Strands L)} {j : Fin L} {a : Fin 4}
    (h : (j,a) ∉ s) (σ : Fin L → Fin 5) :
    project (insert (j,a) s) = σ ↔
    (∀ i, i ≠ j → project s i = σ i) ∧ (σ j).val = (project s j).val + 1 := by
  have h' := (erase_condition (Finset.mem_insert_self (j,a) s)
    (project s)).mp (by rw [Finset.erase_insert h])
  constructor
  · rintro rfl
    exact ⟨fun i hi => (h'.1 i hi).symm, h'.2⟩
  · rintro ⟨hn,he⟩
    funext i
    by_cases hi : i = j
    · subst i
      exact Fin.ext (h'.2.trans he.symm)
    · exact (h'.1 i hi).trans (hn i hi)

private theorem sqrtFour : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrtSix : (Real.sqrt 6 : ℂ)^2 = 6 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sqrtSix_ne : (Real.sqrt 6 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private theorem local_plus (a b : Fin 5) :
    (a.val : ℂ) * (if a.val = b.val + 1 then weight b else 0) = weight a * raising a b := by
  have h := sqrtSix_ne
  fin_cases a <;> fin_cases b <;> norm_num [weight, Nat.choose, raising, sqrtFour]
  field_simp
  norm_num [sqrtSix]

private theorem local_minus (a b : Fin 5) :
    (4 - (a.val : ℂ)) * (if b.val = a.val + 1 then weight b else 0) =
      weight a * raisingᴴ a b := by
  have h := sqrtSix_ne
  fin_cases a <;> fin_cases b <;>
    norm_num [weight, Nat.choose, raising, Matrix.conjTranspose_apply, Complex.star_def,
      sqrtFour]
  field_simp
  norm_num [sqrtSix]

private theorem weights_off (α σ : Fin L → Fin 5) (j : Fin L)
    (ho : ∀ i, i ≠ j → α i = σ i) (t : ℂ) (cond : Prop) [Decidable cond] (r : ℂ)
    (ht : t * (if cond then weight (σ j) else 0) = weight (α j) * r) :
    t * (if cond then normConfig σ else 0) = normConfig α * r := by
  have h : ∏ i ∈ ({j}ᶜ : Finset (Fin L)), weight (α i) =
      ∏ i ∈ ({j}ᶜ : Finset (Fin L)), weight (σ i) := by
    exact Finset.prod_congr rfl fun i hi => congrArg weight (ho i (by simpa using hi))
  rw [normConfig, normConfig, Fintype.prod_eq_mul_prod_compl j,
    Fintype.prod_eq_mul_prod_compl j (fun i => weight (α i)), h, mul_right_comm, ← ht]
  split <;> simp [mul_assoc]

theorem plus_intertwines (j : Fin L) :
    (∑ a : Fin 4, bitPlus (j,a)) * V L = V L * siteOp j raising := by
  ext s σ
  rw [Matrix.sum_mul, Matrix.sum_apply, V_times, siteOp_apply, normalize_config]
  simp only [bitPlus_V, ← Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun a ha => show V L (s.erase (j,a)) σ =
      if (∀ i, i ≠ j → project s i = σ i) ∧ (project s j).val = (σ j).val + 1
      then normConfig σ else 0 from by
        rw [apply_config]
        simp only [erase_condition (Finset.mem_filter.mp ha).2]), Finset.sum_const,
    nsmul_eq_mul]
  by_cases ho : ∀ i, i ≠ j → project s i = σ i
  · rw [ite_and, ite_eq_left ho, ite_eq_left ho]
    exact weights_off (project s) σ j ho ((project s j).val : ℂ)
      ((project s j).val = (σ j).val + 1) (raising (project s j) (σ j))
      (local_plus (project s j) (σ j))
  · rw [ite_and, ite_eq_right ho, ite_eq_right ho, mul_zero, mul_zero]

theorem minus_intertwines (j : Fin L) :
    (∑ a : Fin 4, bitMinus (j,a)) * V L = V L * siteOp j raisingᴴ := by
  ext s σ
  rw [Matrix.sum_mul, Matrix.sum_apply, V_times, siteOp_apply, normalize_config]
  simp only [bitMinus_V, ← Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun a ha => show V L (insert (j,a) s) σ =
      if (∀ i, i ≠ j → project s i = σ i) ∧ (σ j).val = (project s j).val + 1
      then normConfig σ else 0 from by
        rw [apply_config]
        simp only [insert_condition (Finset.mem_filter.mp ha).2]), Finset.sum_const,
    nsmul_eq_mul]
  have he : (Finset.univ.filter fun a : Fin 4 => (j,a) ∉ s) = (siteSet s j)ᶜ := by
    ext; simp
  rw [he, Finset.card_compl, Fintype.card_fin,
    Nat.cast_sub (by simpa using Finset.card_le_univ (siteSet s j)), Nat.cast_ofNat]
  by_cases ho : ∀ i, i ≠ j → project s i = σ i
  · rw [ite_and, ite_eq_left ho, ite_eq_left ho]
    exact weights_off (project s) σ j ho (4 - ((project s j).val : ℂ))
      ((σ j).val = (project s j).val + 1) (raisingᴴ (project s j) (σ j))
      (local_minus (project s j) (σ j))
  · rw [ite_and, ite_eq_right ho, ite_eq_right ho, mul_zero, mul_zero]

theorem z_intertwines (j : Fin L) :
    (∑ a : Fin 4, bitZ (j,a)) * V L = V L * siteOp j magneticZ := by
  ext s σ
  rw [Matrix.sum_mul, Matrix.sum_apply, V_times, siteOp_apply]
  simp only [bitZ, diagonal_mul, ← Finset.sum_mul]
  have hz : (∑ a : Fin 4, if (j,a) ∈ s then (1:ℂ)/2 else -1/2) =
      ((project s j).val : ℂ) - 2 := by
    have ht (a : Fin 4) :
        (if (j,a) ∈ s then (1:ℂ)/2 else -1/2) =
          (if (j,a) ∈ s then (1:ℂ) else 0) - 1/2 := by split <;> norm_num
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num [project, siteSet]
  rw [hz, V_apply]
  by_cases h : project s = σ
  · subst σ
    simp only [↓reduceIte]
    rw [mul_comm]
    congr 1
    generalize project s j = a
    fin_cases a <;> norm_num [magneticZ]
  rw [ite_eq_right h, mul_zero]
  split
  · next ho =>
    have hj : project s j ≠ σ j := fun he =>
      h (funext fun i => by by_cases e : i = j; exact e ▸ he; exact ho i e)
    simp [magneticZ, hj]
  · simp

end Haldane.Model.Minor
