import Haldane.Model.SpinCharge

/-!
# Four strands per spin-two site

A binary word is a subset of sites paired with strand numbers. Projection
counts the occupied strands at each site. The fiber sizes give the exact
normalization of the symmetric embedding.
-/
noncomputable section
namespace Haldane.Model.Minor

open Matrix

abbrev Strands (L : ℕ) := Fin L × Fin 4

variable {L : ℕ}

def siteSet (s : Finset (Strands L)) (i : Fin L) : Finset (Fin 4) :=
  Finset.univ.filter fun a => (i, a) ∈ s

@[simp] theorem mem_siteSet (s : Finset (Strands L)) (i : Fin L) (a : Fin 4) :
    a ∈ siteSet s i ↔ (i, a) ∈ s := by simp [siteSet]

def project (s : Finset (Strands L)) (i : Fin L) : Fin 5 :=
  ⟨(siteSet s i).card, Nat.lt_succ_of_le (by
    simpa using Finset.card_le_univ (siteSet s i))⟩

theorem occupation_project (s : Finset (Strands L)) :
    (occupation (project s)).val = s.card := by
  change (∑ i, (siteSet s i).card) = _
  simp only [siteSet, Finset.card_filter]
  rw [← Fintype.sum_prod_type (fun p : Strands L => if p ∈ s then 1 else (0 : ℕ))]
  simp

def assemble (v : Fin L → Finset (Fin 4)) : Finset (Strands L) :=
  Finset.univ.filter fun p => p.2 ∈ v p.1

@[simp] theorem siteSet_assemble (v : Fin L → Finset (Fin 4)) (i : Fin L) :
    siteSet (assemble v) i = v i := by
  ext a
  simp [assemble]

@[simp] theorem assemble_siteSet (s : Finset (Strands L)) :
    assemble (siteSet s) = s := by
  ext ⟨i, a⟩
  simp [assemble]

theorem project_surjective : Function.Surjective (@project L) := by
  intro σ
  refine ⟨assemble (fun i => Finset.univ.filter fun a : Fin 4 => a.val < (σ i).val), ?_⟩
  funext i
  apply Fin.ext
  simp only [project, siteSet_assemble, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.le_of_lt_succ (σ i).isLt)

def normalize (s : Finset (Strands L)) : ℝ :=
  ∏ i, (Real.sqrt ((Nat.choose 4 ((project s) i).val : ℕ) : ℝ))⁻¹

theorem normalize_pos (s : Finset (Strands L)) : 0 < normalize s := by
  refine Finset.prod_pos fun i _ => inv_pos.mpr (Real.sqrt_pos.2 ?_)
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (project s i).isLt)

/-- Every choice of a local subset of the prescribed cardinality gives a
unique strand word projecting to the requested configuration. -/
def fiberEquiv (σ : Fin L → Fin 5) :
    {s : Finset (Strands L) // project s = σ} ≃
      ((i : Fin L) → {a : Finset (Fin 4) // a.card = (σ i).val}) where
  toFun s i := ⟨siteSet s.val i, congrArg Fin.val (congrFun s.property i)⟩
  invFun v := ⟨assemble (fun i => (v i).val), by
    funext i
    apply Fin.ext
    simp only [project, siteSet_assemble, (v i).property]⟩
  left_inv s := Subtype.ext (assemble_siteSet s.val)
  right_inv v := funext fun i => Subtype.ext (siteSet_assemble _ i)

def multiplicity (σ : Fin L → Fin 5) : ℕ := ∏ i, Nat.choose 4 (σ i).val

theorem fiber_card (σ : Fin L → Fin 5) :
    Fintype.card {s : Finset (Strands L) // project s = σ} = multiplicity σ := by
  rw [Fintype.card_congr (fiberEquiv σ), Fintype.card_pi]
  simp [Fintype.card_finset_len, multiplicity]

theorem multiplicity_pos (σ : Fin L → Fin 5) : 0 < multiplicity σ :=
  Finset.prod_pos fun i _ => Nat.choose_pos (Nat.le_of_lt_succ (σ i).isLt)

theorem normalize_sq (s : Finset (Strands L)) :
    normalize s ^ 2 = (multiplicity (project s) : ℝ)⁻¹ := by
  rw [normalize, ← Finset.prod_pow, multiplicity, Nat.cast_prod, ← Finset.prod_inv_distrib]
  simp only [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

def embedding (L : ℕ) : Matrix (Finset (Strands L)) (Fin L → Fin 5) ℝ :=
  Matrix.of fun s σ => if project s = σ then normalize s else 0

theorem embedding_orth (L : ℕ) :
    (embedding L)ᵀ * embedding L = 1 := by
  ext σ τ
  simp only [embedding, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h : σ = τ
  · subst τ
    rw [ite_eq_left rfl]
    have he (s : Finset (Strands L)) :
        (if project s = σ then normalize s else 0) *
          (if project s = σ then normalize s else 0) =
        if project s = σ then (multiplicity σ : ℝ)⁻¹ else 0 := by
      split
      · next hs => rw [← sq, normalize_sq, hs]
      · simp
    simp_rw [he]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      fiber_card, mul_inv_cancel₀]
    exact_mod_cast (multiplicity_pos σ).ne'
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro s _
    by_cases e : project s = σ
    · simp [e, h]
    · simp [e]

end Haldane.Model.Minor
