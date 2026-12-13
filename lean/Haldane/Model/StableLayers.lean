import Haldane.Model.StableLayerIndex
import Haldane.Model.StableGateForm
import Haldane.Model.StableRegroup
import Haldane.Model.StableMul

/-!
# Spatial checkerboard layers on the symmetric strand space

The maps V are rectangular isometries. In each layer their normalizing
factors split into one factor per two-site gate. Between layers the
adjacent factors Vᴴ V cancel. In particular the sandwich used in the
spatial determinant estimate never needs stability of a square root.
-/
noncomputable section
namespace Haldane.Stable
open Haldane.Model Haldane.Model.Minor Matrix

variable {n : ℕ}

def layerStrands (hn : Even n) (b : Bool) :
    (LayerIndex n b × Strands 2) ≃ Strands n :=
  (Equiv.prodAssoc (LayerIndex n b) (Fin 2) (Fin 4)).symm.trans
    (Equiv.prodCongr (layerEquiv hn b) (Equiv.refl (Fin 4)))

theorem layer_project (hn : Even n) (b : Bool) (s : Finset (Strands n))
    (i : LayerIndex n b) (j : Fin 2) :
    project (restrict (layerStrands hn b) s i) j = project s (layerEquiv hn b (i,j)) := by
  have h : siteSet (restrict (layerStrands hn b) s i) j = siteSet s (layerEquiv hn b (i,j)) := by
    ext a
    simp only [mem_siteSet, mem_restrict]
    rfl
  exact Fin.ext (congrArg Finset.card h)

theorem layer_normalize (hn : Even n) (b : Bool) (s : Finset (Strands n)) :
    normalize s = ∏ i : LayerIndex n b, normalize (restrict (layerStrands hn b) s i) := by
  unfold Minor.normalize
  rw [← (layerEquiv hn b).prod_comp, Fintype.prod_prod_type]
  simp only [layer_project]

theorem layer_regroup (hn : Even n) (b : Bool) (R : Gate) :
    V n * spaceLayer R n b * (V n)ᴴ =
      regroup (layerStrands hn b) (V 2 * gateForm R * (V 2)ᴴ) := by
  ext s t
  rw [V_conjugate, layer_normalize hn b s, layer_normalize hn b t]
  have h (i : Fin n) : i ∈ Finset.univ.filter (fun j : Fin n => decide (Odd j.val) = b)
      ↔ decide (Odd i.val) = b := by simp
  simp only [spaceLayer, Matrix.of_apply, Finset.prod_subtype _ h, Complex.ofReal_prod,
    regroup, V_conjugate, gateForm, layer_project, layerEquiv_zero, layerEquiv_one,
    Finset.prod_mul_distrib]

/-- Both spatial layers have stable symbols. -/
theorem stable_spaceLayer (hn : Even n) (b : Bool) {R : Gate}
    (h : IsStable (V 2 * gateForm R * (V 2)ᴴ)) :
    IsStable (V n * spaceLayer R n b * (V n)ᴴ) := by
  rw [layer_regroup hn]
  exact stable_regroup _ h

theorem stable_sandwich_mul {A B : Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ}
    (ha : IsStable (V n * A * (V n)ᴴ)) (hb : IsStable (V n * B * (V n)ᴴ)) :
    IsStable (V n * (A * B) * (V n)ᴴ) := by
  have h := ha.mul hb
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (V n)ᴴ (V n), V_orth,
    Matrix.one_mul] using h

theorem stable_sandwich_power {A B : Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ}
    (ha : IsStable (V n * A * (V n)ᴴ)) (hb : IsStable (V n * B * (V n)ᴴ)) (r : ℕ) :
    IsStable (V n * ((A * B) ^ r * A) * (V n)ᴴ) := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    rw [pow_succ', Matrix.mul_assoc (A*B)]
    exact stable_sandwich_mul (stable_sandwich_mul ha hb) ih

theorem stable_space_power (hn : Even n) {R : Gate}
    (h : IsStable (V 2 * gateForm R * (V 2)ᴴ)) (r : ℕ) :
    IsStable (V n * ((spaceLayer R n false * spaceLayer R n true) ^ r *
      spaceLayer R n false) * (V n)ᴴ) :=
  stable_sandwich_power (stable_spaceLayer hn false h) (stable_spaceLayer hn true h) r

end Haldane.Stable
