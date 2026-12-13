import Haldane.Model.StableProduct
import Haldane.Model.StablePair

/-!
# The four coefficients left by an exchange

The frozen positions select exactly the prescribed intersection outside
the two free coordinates. The two remaining rows and columns of each
cardinality contribute six entries, of which two agree by symmetry.
-/
noncomputable section
namespace Haldane.Stable
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sliceOut (I : Finset ι) (i j : ι) (x y : ℂ) (k : ι) : ℂ × ℂ :=
  if k = i then (1, x) else if k = j then (1, y) else if k ∈ I then (0,1) else (1,0)

def sliceIn (I : Finset ι) (i j : ι) (u v : ℂ) : ι → ℂ × ℂ := sliceOut Iᶜ i j u v

omit [Fintype ι] in
theorem sliceOut_closed (I : Finset ι) (i j : ι) {x y : ℂ} (hx : 0 ≤ x.im) (hy : 0 ≤ y.im)
    (k : ι) : ClosedPair (sliceOut I i j x y k) := by
  unfold sliceOut
  split_ifs
  · exact ClosedPair.one hx
  · exact ClosedPair.one hy
  · exact ClosedPair.infinity
  · exact ClosedPair.one (by simp)

theorem sliceIn_closed (I : Finset ι) (i j : ι) {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im)
    (k : ι) : ClosedPair (sliceIn I i j u v k) :=
  sliceOut_closed Iᶜ i j hu hv k

private def agrees (I S : Finset ι) (i j : ι) : Prop :=
  ∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ I)

variable {I : Finset ι} {i j : ι}

private theorem mon_ok (S : Finset ι) (hij : i ≠ j) (x y : ℂ) (h : agrees I S i j) :
    mon (sliceOut I i j x y) S = (if i ∈ S then x else 1) * (if j ∈ S then y else 1) := by
  unfold mon
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (show j ∈ (univ : Finset ι).erase i by simp [hij.symm])]
  have hp : (∏ k ∈ ((univ : Finset ι).erase i).erase j,
      if k ∈ S then (sliceOut I i j x y k).2 else (sliceOut I i j x y k).1) = 1 := by
    refine prod_eq_one fun k hk => ?_
    simp only [mem_erase] at hk
    simp only [h k hk.2.1 hk.1]
    by_cases e : k ∈ I <;> simp [sliceOut, hk.2.1, hk.1, e]
  rw [hp]
  simp [sliceOut, hij.symm]

private theorem mon_ne_zero {S : Finset ι} {x y : ℂ} (h : mon (sliceOut I i j x y) S ≠ 0) :
    agrees I S i j := by
  intro k hi hj
  have hk : (if k ∈ S then (sliceOut I i j x y k).2 else (sliceOut I i j x y k).1) ≠ 0 :=
    fun hz => h (prod_eq_zero (mem_univ k) hz)
  by_cases hs : k ∈ S <;> by_cases he : k ∈ I <;> simp_all [sliceOut]

private theorem sum_free (hi : i ∉ I) (hj : j ∉ I) (hij : i ≠ j)
    (f : Finset ι → ℂ) (hf : ∀ S, f S ≠ 0 → agrees I S i j) :
    ∑ S, f S = f I + f (insert i I) + f (insert j I) + f (insert i (insert j I)) := by
  let A : Finset (Finset ι) := {I, insert i I, insert j I, insert i (insert j I)}
  have heq : ∑ S, f S = ∑ S ∈ A, f S := by
    apply (sum_subset (subset_univ A) ?_).symm
    intro S _ hS
    by_contra hne
    have hc := hf S hne
    apply hS
    simp only [A, mem_insert, mem_singleton]
    by_cases his : i ∈ S <;> by_cases hjs : j ∈ S
    · right; right; right
      ext k
      by_cases ki : k = i
      · simp [ki, his]
      by_cases kj : k = j
      · simp [kj, hjs]
      simp [ki, kj, hc k ki kj]
    · right; left
      ext k
      by_cases ki : k = i
      · simp [ki, his]
      by_cases kj : k = j
      · simp [kj, hjs, hj, hij.symm]
      simp [ki, hc k ki kj]
    · right; right; left
      ext k
      by_cases ki : k = i
      · simp [ki, his, hi, hij]
      by_cases kj : k = j
      · simp [kj, hjs]
      simp [kj, hc k ki kj]
    · left
      ext k
      by_cases ki : k = i
      · simp [ki, his, hi]
      by_cases kj : k = j
      · simp [kj, hjs, hj]
      exact hc k ki kj
  have neq {S T : Finset ι} (k : ι) (hn : k ∉ S) (hm : k ∈ T) : S ≠ T := by
    rintro rfl; contradiction
  rw [heq]
  unfold A
  rw [sum_insert, sum_insert, sum_insert, sum_singleton]
  · ring
  · simpa only [mem_singleton] using
      (neq (S := insert j I) (T := insert i (insert j I)) i (by simp [hij,hi]) (by simp))
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨neq j (by simp [hij.symm,hj]) (by simp), neq j (by simp [hij.symm,hj]) (by simp)⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨neq i hi (by simp), neq j hj (by simp), neq i hi (by simp)⟩

theorem slice_symbol {D : Matrix (Finset ι) (Finset ι) ℂ}
    (hc : ∀ s t, s.card ≠ t.card → D s t = 0) (hm : ∀ s t, D s t = D t s)
    (hi : i ∉ I) (hj : j ∉ I) (hij : i ≠ j) (x y u v : ℂ) :
    symbol D (sliceOut I i j x y) (sliceIn I i j u v) =
      D (insert i (insert j I)) (insert i (insert j I))*x*y + D I I*u*v +
      D (insert i I) (insert i I)*x*v + D (insert j I) (insert j I)*y*u +
      D (insert i I) (insert j I)*(x*u+y*v) := by
  let X := fun s => mon (sliceOut I i j x y) s
  let Y := fun t => mon (sliceIn I i j u v) tᶜ
  have outer : ∀ s, (∑ t, D s t * X s * Y t) ≠ 0 → agrees I s i j := by
    intro s h
    apply mon_ne_zero (x := x) (y := y)
    intro e
    exact h (by simp [X, e])
  have inner (s : Finset ι) : ∀ t, D s t * X s * Y t ≠ 0 → agrees I t i j := by
    intro t h k ki kj
    have ht : mon (sliceOut Iᶜ i j u v) tᶜ ≠ 0 :=
      fun ht => h (by simp [Y, sliceIn, ht])
    exact not_iff_not.mp (by simpa only [mem_compl] using mon_ne_zero ht k ki kj)
  have evalX (s : Finset ι) (hs : agrees I s i j) :
      X s = (if i ∈ s then x else 1)*(if j ∈ s then y else 1) := mon_ok s hij x y hs
  have evalY (s : Finset ι) (hs : agrees I s i j) :
      Y s = (if i ∈ s then 1 else u)*(if j ∈ s then 1 else v) := by
    have hc' : agrees Iᶜ sᶜ i j := fun k ki kj => by
      simpa only [mem_compl] using (not_congr (hs k ki kj))
    unfold Y sliceIn
    rw [mon_ok sᶜ hij u v hc']
    by_cases hsi : i ∈ s <;> by_cases hsj : j ∈ s <;> simp [hsi,hsj]
  have h0 : agrees I I i j := fun _ _ _ => Iff.rfl
  have h1 : agrees I (insert i I) i j := fun k ki _ => by simp [ki]
  have h2 : agrees I (insert j I) i j := fun k _ kj => by simp [kj]
  have h3 : agrees I (insert i (insert j I)) i j := fun k ki kj => by simp [ki,kj]
  have hD (s t : Finset ι) (h : s.card ≠ t.card) : D s t = 0 := hc s t h
  change (∑ s, ∑ t, D s t * X s * Y t) = _
  rw [sum_free hi hj hij _ outer]
  simp_rw [show ∀ s, (∑ t, D s t * X s * Y t) = _ from
    fun s => sum_free hi hj hij _ (inner s)]
  simp only [evalX _ h0, evalX _ h1, evalX _ h2, evalX _ h3,
    evalY _ h0, evalY _ h1, evalY _ h2, evalY _ h3]
  have hi' : i ∉ insert j I := by simp [hij,hi]
  rw [hm (insert j I) (insert i I)]
  simp (disch := (simp only [card_insert_of_notMem hi, card_insert_of_notMem hj,
    card_insert_of_notMem hi']; omega)) only [hD]
  simp [hi, hj, hij, hij.symm]
  ring

end Haldane.Stable
