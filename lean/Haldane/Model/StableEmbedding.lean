import Haldane.Model.StableProduct
import Haldane.Model.StableBlur
import Haldane.Model.StableGateSymbols
import Haldane.Model.StableUnit

/-!
# A two-strand operator on an arbitrary finite set

The spectators carry the identity, whose symbol is the product of one
anti-diagonal bilinear form per spectator. The proof splits the two local
occupation bits off the sum over all configurations.
-/

noncomputable section
namespace Haldane.Stable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairIndex (i j : ι) (b : Bool) : ι := if b then j else i

def pairBits (i j : ι) (S : Finset ι) : Finset Bool :=
  Finset.univ.filter fun b => pairIndex i j b ∈ S

def embedPair (i j : ι) (D : Matrix (Finset Bool) (Finset Bool) ℂ) :
    Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.of fun S T =>
    if S \ {i,j} = T \ {i,j} then D (pairBits i j S) (pairBits i j T) else 0

private def merge (i j : ι) (R : Finset ι) (P : Finset Bool) : Finset ι :=
  let T := if true ∈ P then insert j R else R
  if false ∈ P then insert i T else T

private theorem spectators (i j : ι) :
    (Finset.univ : Finset ι) = insert i (insert j ({i,j} : Finset ι)ᶜ) := by
  ext k
  by_cases h : k = i <;> by_cases h' : k = j <;> simp [h, h']

private theorem split_sum {i j : ι} (h : i ≠ j) (f : Finset ι → ℂ) :
    ∑ S, f S = ∑ R ∈ (({i,j} : Finset ι)ᶜ).powerset, ∑ P, f (merge i j R P) := by
  have hi : i ∉ insert j ({i,j} : Finset ι)ᶜ := by simp [h]
  have hj : j ∉ ({i,j} : Finset ι)ᶜ := by simp
  rw [← Finset.powerset_univ, spectators i j, Finset.sum_powerset_insert hi,
    Finset.sum_powerset_insert hj, Finset.sum_powerset_insert hj]
  have hs : (Finset.univ : Finset (Finset Bool)) = {∅,{true},{false},{false,true}} := by decide
  simp only [hs, Finset.sum_insert (by decide : (∅ : Finset Bool) ∉
      ({ {true},{false},{false,true} } : Finset (Finset Bool))),
    Finset.sum_insert (by decide : ({true} : Finset Bool) ∉
      ({ {false},{false,true} } : Finset (Finset Bool))),
    Finset.sum_insert (by decide : ({false} : Finset Bool) ∉
      ({ {false,true} } : Finset (Finset Bool))),
    Finset.sum_singleton, Finset.sum_add_distrib, merge]
  simp [add_assoc]

omit [Fintype ι] in
private theorem mem_merge {i j : ι} (h : i ≠ j) {R : Finset ι}
    (hi : i ∉ R) (hj : j ∉ R) (P : Finset Bool) :
    (i ∈ merge i j R P ↔ false ∈ P) ∧ (j ∈ merge i j R P ↔ true ∈ P) ∧
    (∀ k, k ≠ i → k ≠ j → (k ∈ merge i j R P ↔ k ∈ R)) := by
  by_cases h₁ : false ∈ P <;> by_cases h₂ : true ∈ P <;>
    simp [merge, h₁, h₂, h, Ne.symm h, hi, hj] <;> intros <;> simp_all

private theorem outside {i j : ι} {R : Finset ι} (hr : R ∈ (({i,j} : Finset ι)ᶜ).powerset) :
    i ∉ R ∧ j ∉ R := by
  have hs := Finset.mem_powerset.mp hr
  exact ⟨fun h => (by simpa using hs h : False), fun h => (by simpa using hs h : False)⟩

private theorem merge_eval {i j : ι} (h : i ≠ j) {R : Finset ι}
    (hr : R ∈ (({i,j} : Finset ι)ᶜ).powerset) (P : Finset Bool) :
    pairBits i j (merge i j R P) = P ∧ merge i j R P \ {i,j} = R := by
  obtain ⟨hi,hj⟩ := outside hr
  obtain ⟨h₁,h₂,h₃⟩ := mem_merge h hi hj P
  constructor
  · ext b
    simp only [pairBits, Finset.mem_filter, Finset.mem_univ, true_and]
    cases b <;> simp [pairIndex, h₁, h₂]
  · ext k
    by_cases ki : k = i
    · subst k; simp [hi]
    by_cases kj : k = j
    · subst k; simp [hj]
    simp [ki, kj, h₃ k ki kj]

private def rest (i j : ι) (x : ι → ℂ × ℂ) (R : Finset ι) : ℂ :=
  ∏ k ∈ ({i,j} : Finset ι)ᶜ, if k ∈ R then (x k).2 else (x k).1

private theorem mon_split {i j : ι} (h : i ≠ j) (x : ι → ℂ × ℂ)
    (S : Finset ι) (P : Finset Bool) (R : Finset ι)
    (h₁ : i ∈ S ↔ false ∈ P) (h₂ : j ∈ S ↔ true ∈ P)
    (h₃ : ∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ R)) :
    mon x S = mon (x ∘ pairIndex i j) P * rest i j x R := by
  have hi : i ∉ insert j ({i,j} : Finset ι)ᶜ := by simp [h]
  have hj : j ∉ ({i,j} : Finset ι)ᶜ := by simp
  unfold mon rest
  rw [spectators i j, Finset.prod_insert hi, Finset.prod_insert hj, Fintype.prod_bool]
  simp only [Function.comp_apply, pairIndex, Bool.false_eq_true, ↓reduceIte, h₁, h₂]
  have hr : (∏ k ∈ ({i,j} : Finset ι)ᶜ, if k ∈ S then (x k).2 else (x k).1) =
      ∏ k ∈ ({i,j} : Finset ι)ᶜ, if k ∈ R then (x k).2 else (x k).1 := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [h₃ k hk.1 hk.2]
  rw [hr]
  ring

private theorem merge_mon {i j : ι} (h : i ≠ j) {R : Finset ι}
    (hr : R ∈ (({i,j} : Finset ι)ᶜ).powerset) (P : Finset Bool) (x y : ι → ℂ × ℂ) :
    mon x (merge i j R P) = mon (x ∘ pairIndex i j) P * rest i j x R ∧
    mon y (merge i j R P)ᶜ = mon (y ∘ pairIndex i j) Pᶜ * rest i j y Rᶜ := by
  obtain ⟨hi,hj⟩ := outside hr
  obtain ⟨h₁,h₂,h₃⟩ := mem_merge h hi hj P
  refine ⟨mon_split h _ _ _ _ h₁ h₂ h₃, mon_split h _ _ _ _ ?_ ?_ ?_⟩
  · simp [h₁]
  · simp [h₂]
  · intro k ki kj; simp [h₃ k ki kj]

private theorem spectators_sum (i j : ι) (x y : ι → ℂ × ℂ) :
    (∑ R ∈ (({i,j} : Finset ι)ᶜ).powerset, rest i j x R * rest i j y Rᶜ) =
      ∏ k ∈ ({i,j} : Finset ι)ᶜ, ((x k).2 * (y k).1 + (x k).1 * (y k).2) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun R hr => ?_
  have he : (({i,j} : Finset ι)ᶜ) ∩ R = R := Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hr)
  unfold rest
  rw [← Finset.prod_mul_distrib, ← Finset.prod_inter_mul_prod_sdiff _ R, he]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    simp [hk]
  · refine Finset.prod_congr rfl fun k hk => ?_
    simp [(Finset.mem_sdiff.mp hk).2]

theorem symbol_embedPair {i j : ι} (h : i ≠ j) (D : Matrix (Finset Bool) (Finset Bool) ℂ)
    (x y : ι → ℂ × ℂ) :
    symbol (embedPair i j D) x y = symbol D (x ∘ pairIndex i j) (y ∘ pairIndex i j) *
      ∏ k ∈ ({i,j} : Finset ι)ᶜ, ((x k).2 * (y k).1 + (x k).1 * (y k).2) := by
  rw [← spectators_sum, Finset.mul_sum, symbol, split_sum h]
  refine Finset.sum_congr rfl fun R hr => ?_
  rw [symbol, Finset.sum_mul]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [split_sum h, Finset.sum_mul, Finset.sum_eq_single R]
  · refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [embedPair, Matrix.of_apply, (merge_eval h hr P).1, (merge_eval h hr P).2,
      (merge_eval h hr Q).1, (merge_eval h hr Q).2, ↓reduceIte, (merge_mon h hr P x y).1,
      (merge_mon h hr Q x y).2]
    ring
  · intro T ht htR
    refine Finset.sum_eq_zero fun Q _ => ?_
    simp [embedPair, (merge_eval h hr P).2, (merge_eval h ht Q).2, Ne.symm htR]
  · exact fun hf => False.elim (hf hr)

theorem stable_embedPair {i j : ι} (h : i ≠ j) (D : Matrix (Finset Bool) (Finset Bool) ℂ)
    (hD : ∀ x y, (∀ k, Interior (x k)) → (∀ k, Interior (y k)) → symbol D x y ≠ 0) :
    IsStable (embedPair i j D) := by
  apply stable_of_interior
  intro x y hx hy
  rw [symbol_embedPair h]
  exact mul_ne_zero (hD _ _ (fun k => hx _) (fun k => hy _))
    (Finset.prod_ne_zero_iff.mpr fun k _ => (hx k).pairing_ne_zero (hy k))

omit [Fintype ι] in
private theorem mem_pairBits (i j : ι) (S : Finset ι) (b : Bool) :
    b ∈ pairBits i j S ↔ pairIndex i j b ∈ S := by
  simp only [pairBits, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype ι] in
private theorem eq_of_pairBits (i j : ι) {S T : Finset ι} (hr : S \ {i,j} = T \ {i,j}) :
    pairBits i j S = pairBits i j T ↔ S = T := by
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  ext k
  by_cases ki : k = i
  · subst k
    simpa only [mem_pairBits, pairIndex, Bool.false_eq_true, ↓reduceIte] using
      Finset.ext_iff.mp h false
  by_cases kj : k = j
  · subst k
    simpa only [mem_pairBits, pairIndex, ↓reduceIte] using Finset.ext_iff.mp h true
  simpa [ki, kj] using Finset.ext_iff.mp hr k

omit [Fintype ι] in
private theorem swap_pairBits (i j : ι) (S : Finset ι) :
    (Equiv.swap false true).finsetCongr (pairBits i j S) =
    pairBits i j ((Equiv.swap i j).finsetCongr S) := by
  ext b
  simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, mem_pairBits]
  cases b <;> simp [pairIndex]

omit [Fintype ι] in
private theorem swap_rest (i j : ι) (S : Finset ι) :
    (Equiv.swap i j).finsetCongr S \ {i,j} = S \ {i,j} := by
  ext k
  by_cases ki : k = i
  · subst k; simp
  by_cases kj : k = j
  · subst k; simp
  simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne ki kj, ki, kj]

omit [Fintype ι] in
theorem embedPair_swapStep {i j : ι} (_h : i ≠ j) (k : ℕ) :
    embedPair i j (swapStep false true k) = swapStep i j k := by
  ext S T
  simp only [embedPair, swapStep, Matrix.of_apply, swap_pairBits]
  by_cases h : S \ {i,j} = T \ {i,j}
  · have hs := (swap_rest i j S).trans h
    simp only [h, ↓reduceIte, eq_of_pairBits i j h, eq_of_pairBits i j hs]
  · have hst : S ≠ T := fun e => h (by rw [e])
    have hsw : (Equiv.swap i j).finsetCongr S ≠ T :=
      fun e => h (by rw [← e, swap_rest])
    simp only [h, hst, hsw, ↓reduceIte, mul_zero, add_zero, zero_div]

omit [Fintype ι] in
theorem embedPair_one (i j : ι) :
    embedPair i j 1 = 1 := by
  ext S T
  simp only [embedPair, Matrix.of_apply, Matrix.one_apply]
  by_cases h : S \ {i,j} = T \ {i,j}
  · simp only [h, ↓reduceIte, eq_of_pairBits i j h]
  · have hst : S ≠ T := fun e => h (by rw [e])
    simp only [h, hst, ↓reduceIte]

theorem embedPair_mul {i j : ι} (h : i ≠ j) (D E : Matrix (Finset Bool) (Finset Bool) ℂ) :
    embedPair i j (D * E) = embedPair i j D * embedPair i j E := by
  ext S T
  have hs : S \ {i,j} ∈ (({i,j} : Finset ι)ᶜ).powerset := by
    exact Finset.mem_powerset.mpr fun k hk => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hk).2
  rw [Matrix.mul_apply, split_sum h, Finset.sum_eq_single (S \ {i,j})]
  · simp only [embedPair, Matrix.of_apply, Matrix.mul_apply]
    by_cases hst : S \ {i,j} = T \ {i,j}
    · rw [ite_eq_left hst]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [(merge_eval h hs P).1, (merge_eval h hs P).2, ↓reduceIte]
      rw [ite_eq_left hst]
    · rw [ite_eq_right hst]
      symm
      refine Finset.sum_eq_zero fun P _ => ?_
      simp only [(merge_eval h hs P).2, hst, ↓reduceIte, mul_zero]
  · intro R hr hne
    refine Finset.sum_eq_zero fun P _ => ?_
    simp only [embedPair, Matrix.of_apply, (merge_eval h hr P).2, Ne.symm hne, ↓reduceIte, zero_mul]
  · exact fun hn => False.elim (hn hs)

/-- The embedding in a larger spin system is a unital algebra map. -/
def embedPairHom {i j : ι} (h : i ≠ j) :
    Matrix (Finset Bool) (Finset Bool) ℂ →ₐ[ℂ] Matrix (Finset ι) (Finset ι) ℂ :=
  AlgHom.mk' {
    toFun := embedPair i j
    map_zero' := by ext S T; simp [embedPair]
    map_one' := embedPair_one i j
    map_add' := by
      intro D E
      ext S T
      simp only [embedPair, Matrix.of_apply, Matrix.add_apply]
      split <;> simp
    map_mul' := embedPair_mul h
  } (by
    intro c D
    change embedPair i j (c • D) = c • embedPair i j D
    ext S T
    simp only [embedPair, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split <;> simp)

theorem embedPair_exp {i j : ι} (h : i ≠ j) (D : Matrix (Finset Bool) (Finset Bool) ℂ) :
    embedPair i j (NormedSpace.exp D) = NormedSpace.exp (embedPair i j D) := by
  open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp (embedPairHom h) (embedPairHom h).toLinearMap.continuous_of_finiteDimensional D

end Haldane.Stable
