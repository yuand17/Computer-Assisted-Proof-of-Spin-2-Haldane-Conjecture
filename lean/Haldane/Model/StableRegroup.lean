import Haldane.Model.StablePair

/-!
# Reindexing independent layers of strand gates

Here `κ` labels disjoint gates, `α` the local strands and `ι` the whole
strand set. The equivalence may put the strands in any order, including
a cyclically shifted layer. A separate change of variables on the two
legs is also allowed.
-/
noncomputable section
namespace Haldane.Stable

variable {κ α ι : Type*} [Fintype κ] [Fintype α] [Fintype ι]
  [DecidableEq κ] [DecidableEq α] [DecidableEq ι]

def restrict (e : (κ × α) ≃ ι) (s : Finset ι) (i : κ) : Finset α :=
  Finset.univ.filter fun a => e (i,a) ∈ s

def regroup (e : (κ × α) ≃ ι) (D : Matrix (Finset α) (Finset α) ℂ) :
    Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.of fun s t => ∏ i, D (restrict e s i) (restrict e t i)

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq α] in
@[simp] theorem mem_restrict (e : (κ × α) ≃ ι) (s : Finset ι) (i : κ) (a : α) :
    a ∈ restrict e s i ↔ e (i,a) ∈ s := by
  simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and]

def restrictEquiv (e : (κ × α) ≃ ι) : Finset ι ≃ (κ → Finset α) where
  toFun := restrict e
  invFun p := Finset.univ.filter fun a => (e.symm a).2 ∈ p (e.symm a).1
  left_inv s := by
    ext a
    simp
  right_inv p := by
    funext i
    ext a
    simp

private theorem sum_restrict (e : (κ × α) ≃ ι) (f : κ → Finset α → ℂ) :
    (∑ s : Finset ι, ∏ i, f i (restrict e s i)) = ∏ i, ∑ a, f i a := by
  rw [Fintype.prod_sum]
  exact (restrictEquiv e).sum_comp (fun p => ∏ i, f i (p i))

omit [DecidableEq κ] in
private theorem mon_restrict (e : (κ × α) ≃ ι) (x : ι → ℂ × ℂ) (s : Finset ι) :
    mon x s = ∏ i, mon (fun a => x (e (i,a))) (restrict e s i) := by
  unfold mon
  rw [← e.prod_comp, Fintype.prod_prod_type]
  simp only [mem_restrict]

omit [DecidableEq κ] [Fintype κ] in
private theorem compl_restrict (e : (κ × α) ≃ ι) (s : Finset ι) (i : κ) :
    restrict e sᶜ i = (restrict e s i)ᶜ := by
  ext a
  simp only [mem_restrict, Finset.mem_compl]

theorem symbol_regroup (e : (κ × α) ≃ ι) (D : Matrix (Finset α) (Finset α) ℂ)
    (x y : ι → ℂ × ℂ) :
    symbol (regroup e D) x y =
      ∏ i, symbol D (fun a => x (e (i,a))) (fun a => y (e (i,a))) := by
  let p (i : κ) (s t : Finset α) :=
    D s t * mon (fun a => x (e (i,a))) s * mon (fun a => y (e (i,a))) tᶜ
  calc
    _ = ∑ s : Finset ι, ∑ t : Finset ι, ∏ i, p i (restrict e s i) (restrict e t i) := by
      unfold symbol
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [mon_restrict e x, mon_restrict e y]
      simp only [regroup, Matrix.of_apply, compl_restrict, p, Finset.prod_mul_distrib]
    _ = ∑ s : Finset ι, ∏ i, ∑ t, p i (restrict e s i) t :=
      Finset.sum_congr rfl fun s _ => sum_restrict e (fun i t => p i (restrict e s i) t)
    _ = _ := sum_restrict e (fun i s => ∑ t, p i s t)

theorem strict_regroup (e : (κ × α) ≃ ι) {D : Matrix (Finset α) (Finset α) ℂ}
    (hD : Strict D) : Strict (regroup e D) := by
  intro x y hx hy
  rw [symbol_regroup]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    hD _ _ (fun a => hx (e (i,a))) (fun a => hy (e (i,a)))

theorem stable_regroup (e : (κ × α) ≃ ι) {D : Matrix (Finset α) (Finset α) ℂ}
    (hD : IsStable D) : IsStable (regroup e D) := by
  have h : Set.MapsTo (regroup e) {M | Strict M} {M | Strict M} :=
    fun _ hm => strict_regroup e hm
  have hc : Continuous (regroup e) := by
    apply continuous_matrix
    intro s t
    simp only [regroup, Matrix.of_apply]
    fun_prop
  exact h.closure hc hD

private theorem mon_finsetCongr (e : κ ≃ ι) (x : κ → ℂ × ℂ) (s : Finset κ) :
    mon (x ∘ e.symm) (e.finsetCongr s) = mon x s := by
  unfold mon
  rw [← e.prod_comp]
  simp only [Function.comp_apply, Equiv.finsetCongr_apply, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]

private theorem finsetCongr_compl (e : κ ≃ ι) (s : Finset κ) :
    (e.finsetCongr s)ᶜ = e.finsetCongr sᶜ := by
  ext i
  simp only [Finset.mem_compl, Equiv.finsetCongr_apply, Finset.mem_map_equiv]

theorem symbol_submatrix (D : Matrix (Finset ι) (Finset ι) ℂ) (e f : κ ≃ ι)
    (x y : κ → ℂ × ℂ) :
    symbol (D.submatrix e.finsetCongr f.finsetCongr) x y =
      symbol D (x ∘ e.symm) (y ∘ f.symm) := by
  unfold symbol
  rw [← e.finsetCongr.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← f.finsetCongr.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [finsetCongr_compl, mon_finsetCongr, mon_finsetCongr]
  rfl

theorem Strict.submatrix {D : Matrix (Finset ι) (Finset ι) ℂ} (hD : Strict D)
    (e f : κ ≃ ι) : Strict (D.submatrix e.finsetCongr f.finsetCongr) := by
  intro x y hx hy
  rw [symbol_submatrix]
  exact hD _ _ (fun i => hx (e.symm i)) (fun i => hy (f.symm i))

theorem IsStable.submatrix {D : Matrix (Finset ι) (Finset ι) ℂ} (hD : IsStable D)
    (e f : κ ≃ ι) : IsStable (D.submatrix e.finsetCongr f.finsetCongr) := by
  let p := fun M : Matrix (Finset ι) (Finset ι) ℂ =>
    M.submatrix e.finsetCongr f.finsetCongr
  have hp : Continuous p := by
    apply continuous_matrix
    intro s t
    simp only [p, Matrix.submatrix_apply]
    fun_prop
  have hm : Set.MapsTo p {M | Strict M} {M | Strict M} :=
    fun _ h => Strict.submatrix h e f
  exact hm.closure hp hD

theorem IsStable.reindex {D : Matrix (Finset ι) (Finset ι) ℂ} (hD : IsStable D)
    (e f : ι ≃ κ) : IsStable (Matrix.reindex e.finsetCongr f.finsetCongr D) :=
  hD.submatrix e.symm f.symm

end Haldane.Stable
