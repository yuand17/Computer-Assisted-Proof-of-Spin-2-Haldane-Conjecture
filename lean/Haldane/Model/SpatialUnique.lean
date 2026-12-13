import Haldane.Model.Levels

/-!
# Identification of ranked spatial weights

Even traces starting at length four determine a nonnegative decreasing
list uniquely. A fixed fourth moment bounds the discarded mass in every
larger power sum. The proof also covers finite lists padded by zero.
-/
namespace Haldane.Model

/-- A nonnegative moment bound controls the head at any positive exponent. -/
theorem spatial_head_le {u : ℕ → ℝ} {p : ℕ} (hp : 0 < p) {a b : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : HasSum (fun i => u i ^ p) a) (hb : a ≤ b) :
    u 0 ≤ b ^ (p : ℝ)⁻¹ := by
  have hb0 := (hs.nonneg fun i => pow_nonneg (hu i) p).trans hb
  rw [Real.le_rpow_inv_iff_of_pos (hu 0) hb0 (by exact_mod_cast hp), Real.rpow_natCast]
  exact (le_hasSum hs 0 (fun j _ => pow_nonneg (hu j) p)).trans hb

/-- Domination of all even moments forces comparison of the leading entries.
Only the dominating list needs to be ordered. -/
theorem spatial_head_mono {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hmv : Antitone v) (h : ∀ m : ℕ, 2 ≤ m → ∃ a b : ℝ,
      HasSum (fun i => u i ^ (2*m)) a ∧ HasSum (fun i => v i ^ (2*m)) b ∧ a ≤ b) :
    u 0 ≤ v 0 := by
  by_contra! hlt
  have hp := (hv 0).trans_lt hlt
  obtain ⟨_, a, _, ha, _⟩ := h 2 le_rfl
  have h0 := ha.nonneg fun i => pow_nonneg (hv i) _
  have h1 : 0 < a+1 := by linarith
  have hr : (v 0)^2 / (u 0)^2 < 1 :=
    (div_lt_one (pow_pos hp 2)).2 (pow_lt_pow_left₀ hlt (hv 0) (by decide))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (pow_pos hp 4) h1) hr
  rw [div_pow, ← pow_mul, ← pow_mul, div_lt_div_iff₀ (by positivity) h1] at hk
  obtain ⟨c, d, hc, hd, hcd⟩ := h (k+2) (by omega)
  have hu0 : u 0 ^ (2*(k+2)) ≤ c :=
    le_hasSum hc 0 (fun j _ => pow_nonneg (hu j) _)
  have hv0 : d ≤ (v 0) ^ (2*k) * a := by
    refine hasSum_le ?_ hd (ha.mul_left ((v 0) ^ (2*k)))
    intro i
    rw [Nat.mul_add, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hv i) (hmv (Nat.zero_le i)) _) (pow_nonneg (hv i) _)
  rw [Nat.mul_add, pow_add, show (2:ℕ)*2 = 4 from rfl, mul_comm] at hu0
  have hvk := pow_nonneg (hv 0) (2*k)
  exact (not_lt_of_ge (hu0.trans (hcd.trans (hv0.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hvk))))) hk

/-- Equality of all even moments of order at least four identifies the
whole ranked list, with multiplicity, even in the presence of ties. -/
theorem ranked_unique {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hmu : Antitone u) (hmv : Antitone v)
    (h : ∀ m : ℕ, 2 ≤ m → ∃ a : ℝ, HasSum (fun i => u i ^ (2*m)) a ∧
      HasSum (fun i => v i ^ (2*m)) a) : u = v := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have ht (m : ℕ) (hm : 2 ≤ m) :
        ∃ a : ℝ, HasSum (fun i => u (i+k) ^ (2*m)) a ∧
          HasSum (fun i => v (i+k) ^ (2*m)) a := by
      obtain ⟨a, hs, hs'⟩ := h m hm
      have he : (∑ i ∈ Finset.range k, u i ^ (2*m)) =
          ∑ i ∈ Finset.range k, v i ^ (2*m) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ih i (Finset.mem_range.mp hi)]
      refine ⟨_, (hasSum_nat_add_iff' k).mpr hs, ?_⟩
      rw [he]
      exact (hasSum_nat_add_iff' k).mpr hs'
    have hku : Antitone (fun i => u (i+k)) :=
      fun _ _ hle => hmu (Nat.add_le_add_right hle _)
    have hkv : Antitone (fun i => v (i+k)) :=
      fun _ _ hle => hmv (Nat.add_le_add_right hle _)
    rw [← Nat.zero_add k]
    apply le_antisymm
    · refine spatial_head_mono (u := fun i => u (i+k)) (v := fun i => v (i+k)) (fun _ => hu _)
        (fun _ => hv _) hkv (fun m hm => ?_)
      obtain ⟨a, ha, hb⟩ := ht m hm
      exact ⟨a, a, ha, hb, le_rfl⟩
    · refine spatial_head_mono (u := fun i => v (i+k)) (v := fun i => u (i+k)) (fun _ => hv _)
        (fun _ => hu _) hku (fun m hm => ?_)
      obtain ⟨a, ha, hb⟩ := ht m hm
      exact ⟨a, a, hb, ha, le_rfl⟩

end Haldane.Model
