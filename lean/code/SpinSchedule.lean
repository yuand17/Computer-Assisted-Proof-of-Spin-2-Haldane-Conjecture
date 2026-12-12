import SpinInvariant

/-! Complete the infinite tail from two one-step purity statements.
We never require a spatial power list for an odd half-length. -/
namespace SpinTwo.Tail
open Real
noncomputable section

theorem start_constant : 7 < Phi 0.001 := by
  have high : exp 8 < 2985 := by
    rw [show (8:ℝ) = (8:ℕ)*(1:ℝ) by norm_num, exp_nat_mul]
    exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by decide : 8 ≠ 0)).trans
      (by norm_num)
  have more : 8.005 < log 3000 := by
    apply (lt_log_iff_exp_lt (by norm_num)).mpr
    have pos := exp_pos 8.005
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp (-0.005)) pos.le
    rw [← exp_add, show (8.005:ℝ)+(-0.005) = 8 by norm_num] at e
    linarith
  have v : V 0.001 < 0.008 := by
    have nn : 0 < V 0.001 := by unfold V; positivity
    apply (pow_lt_pow_iff_left₀ nn.le (by norm_num) (by decide : 4 ≠ 0)).mp
    unfold V
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 0.001),
      show ((3:ℝ)/4)*(↑(4:ℕ)) = (↑(3:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  unfold Phi R
  rw [show (3:ℝ)/0.001 = 3000 by norm_num]
  linarith

theorem gap_from_crossing {q e v T d : ℝ}
    (hq : 0 < q) (small : q ≤ 0.1) (he : 0 ≤ e) (step : e ≤ 0.001)
    (time : 0 < T) (hv : 0 < v) (bound : crossed q e ≤ P v)
    (weight : 3*exp (-(T*d)) ≤ v) :
    rate q T < d := by
  have g : R v ≤ T*d := by
    apply (log_le_iff_le_exp (by positivity : 0 < 3/v)).mpr
    rw [exp_neg, ← div_eq_mul_inv] at weight
    exact (div_le_iff₀ hv).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ (exp_pos _)).mp weight)
  have k := cost_factor hq small
  have a : K q * e ≤ 0.0012275 := by nlinarith [k.1,k.2]
  have nn : 0 < V q := rpow_pos_of_pos hq _
  apply (div_lt_iff₀ time).mpr
  unfold Phi
  linarith only [crossing_cost hq small he step hv bound,g,a,nn]

/-- p w T is a common lower estimate of the two purities at the
corner (w,T). e is 2/w in the simultaneous step, 0 or 1/w on a
thermal-only crossing. These are hypotheses about the physical model. -/
structure LocalBounds (gap : ℕ → ℝ) (p : ℕ → ℝ → ℝ) : Prop where
  grow : ∀ (w : ℕ) (T q : ℝ), 2000 ≤ w → w%2 = 0 → 0 < T →
    0 < q → q ≤ 0.1 → P q ≤ p w T →
    ∃ v : ℝ, 0 < v ∧ crossed q (2/w) ≤ P v ∧
      P (nextQ v (2/w)) ≤ p (w+2) ((1+2/w)*T)
  wide : ∀ (w L : ℕ) (T q : ℝ), 2000 ≤ w → w%2 = 0 → (L = 2*w ∨ L = 2*w+2) →
    0 < T → 0 < q → q ≤ 0.1 → P q ≤ p w T →
    ∃ v : ℝ, 0 < v ∧ crossed q (((L:ℝ)-2*w)/(2*w)) ≤ P v ∧
      3*exp (-(T*gap L)) ≤ v

variable {gap : ℕ → ℝ} {p : ℕ → ℝ → ℝ}

theorem tail (h : LocalBounds gap p) {w : ℕ} {T q : ℝ}
    (hw : 2000 ≤ w) (even : w%2 = 0) (time : 0 < T) (pos : 0 < q)
    (small : q ≤ 0.1) (ready : P q ≤ p w T)
    (k : ℕ) (L : ℕ) (which : L = 2*(w+2*k) ∨ L = 2*(w+2*k)+2) :
    rate q T < gap L := by
  have iterate (j : ℕ) : ∃ u Q : ℝ, 0 < u ∧ 0 < Q ∧ Q ≤ 0.1 ∧
      P Q ≤ p (w+2*j) u ∧ rate q T ≤ rate Q u := by
    induction j with
    | zero => exact ⟨T,q,time,pos,small,by simpa using ready, le_rfl⟩
    | succ j ih =>
      obtain ⟨u,Q,hu,hQ,cap,corner,prev⟩ := ih
      let W := w+2*j
      have wn : 2000 ≤ W := by unfold W; omega
      have we : W%2 = 0 := by unfold W; omega
      obtain ⟨v,hv,low,out⟩ := h.grow W u Q wn we hu hQ cap corner
      have wr : (2000:ℝ) ≤ W := by exact_mod_cast wn
      have wp : 0 < (W : ℝ) := by linarith
      have step : (2:ℝ)/W ≤ 0.001 := (div_le_iff₀ wp).mpr (by linarith)
      obtain ⟨a,b,c⟩ := preserve hQ cap (by positivity) step hu hv low
      rw [show w+2*j.succ = W+2 by unfold W; omega]
      exact ⟨_,_,by positivity,a,b.trans cap,out,prev.trans c⟩
  obtain ⟨u,Q,hu,hQ,cap,corner,prev⟩ := iterate k
  let W := w+2*k
  have wn : 2000 ≤ W := by unfold W; omega
  have we : W%2 = 0 := by unfold W; omega
  obtain ⟨v,hv,low,weight⟩ := h.wide W L u Q wn we which hu hQ cap corner
  have wr : (2000:ℝ) ≤ W := by exact_mod_cast wn
  have lo : 2*(W:ℝ) ≤ L := by exact_mod_cast (show 2*W ≤ L by unfold W; omega)
  have hi : (L:ℝ) ≤ 2*W+2 := by exact_mod_cast (show L ≤ 2*W+2 by unfold W; omega)
  have wp : 0 < (W : ℝ) := by linarith
  have e0 : 0 ≤ ((L:ℝ)-2*W)/(2*W) := div_nonneg (by linarith) (by positivity)
  have e1 : ((L:ℝ)-2*W)/(2*W) ≤ 0.001 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact prev.trans_lt (gap_from_crossing hQ cap e0 e1 hu hv low weight)

/-- Finite small rings use 2/L. Only the finite intermediate window
and one terminal corner remain after the two local estimates. -/
theorem uniform (h : LocalBounds gap p) {w : ℕ} {T : ℝ}
    (hw : 2000 ≤ w) (even : w%2 = 0) (time : 0 < T) (budget : T < 43400)
    (ready : P 0.001 ≤ p w T)
    (fixed : ∀ L : ℕ, 4 ≤ L → L%2 = 0 → 2/(L:ℝ) ≤ gap L)
    (middle : ∀ L : ℕ, 12400 ≤ L → L%2 = 0 → L < 2*w → 1/6200 < gap L) :
    ∃ c : ℝ, 1/6200 < c ∧ ∀ L : ℕ, 4 ≤ L → L%2 = 0 → c ≤ gap L := by
  have init : 7 ≤ T*rate 0.001 T := by
    unfold rate
    rw [mul_div_cancel₀ _ time.ne']
    exact start_constant.le
  apply uniform_gap_of_schedule gap (fun _ => rate 0.001 T) w
    (by norm_num) time budget init _ (fun _ => le_rfl)
  · intro k
    have cover := tail h hw even time (by norm_num) (by norm_num) ready k
    exact ⟨(cover _ (Or.inl rfl)).le, (cover _ (Or.inr rfl)).le⟩
  · intro L low ev hi
    by_cases b : 12400 ≤ L
    · exact middle L b ev hi
    have pos : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
    apply lt_of_lt_of_le _ (fixed L low ev)
    apply (div_lt_div_iff₀ (by norm_num) pos).mpr
    have lim : (L:ℝ) < 12400 := by exact_mod_cast (show L < 12400 by omega)
    linarith

end
end SpinTwo.Tail
#print axioms SpinTwo.Tail.start_constant
#print axioms SpinTwo.Tail.tail
#print axioms SpinTwo.Tail.uniform
