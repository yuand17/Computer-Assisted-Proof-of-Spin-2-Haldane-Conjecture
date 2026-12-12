import SpinEnclosure
import SpinTables

/-! Audit of the accepted handoff through 164 sites. The two alternative
moment tables are used separately, never intersected. -/
namespace SpinTwo.Data

def MonotoneDensity (x : ℤ → ℝ) : Prop :=
  ∀ a b : ℤ, 4 ≤ a → a % 2 = 0 → a < b → b % 2 = 0 →
    x a / a ≤ x b / b

theorem propagate {x : ℤ → ℝ} (mono : MonotoneDensity x)
    (rows : List Row) (valid : ∀ r ∈ rows, ValidRow x r)
    (k p q : ℤ) (hk : 4 ≤ k) (even : k%2 = 0) (hq : 0 < q)
    (start : -(p : ℝ)/q < x k / k)
    (check : passes k p q rows = true) :
    -(37:ℝ)/1000000 < x 164 / 164 := by
  induction rows generalizing k p q with
  | nil =>
    simp only [passes, decide_eq_true_eq] at check
    obtain ⟨rfl,rfl,rfl⟩ := check
    norm_num at start ⊢
    linarith
  | cons r rs ih =>
    simp only [passes, tests, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨later, neven, left, right⟩, rest⟩ := check
    have hn : 0 < r.n := by omega
    have den : 0 < million*r.n := mul_pos (by norm_num [million]) hn
    have incoming := start.le.trans (mono k r.n hk even later neven)
    have passed := step hn hq (valid r (List.mem_cons_self ..)) incoming left right
    exact ih (fun s hs => valid s (List.mem_cons_of_mem _ hs)) r.n r.h
      (million*r.n) (by omega) neven den passed rest

/-- Both certified routes reach the same strict density. The seed is
the shifted density from E₁₀/J > -47.950 and K = 4.76124821542906. -/
theorem handoff_164 {x : ℤ → ℝ} (mono : MonotoneDensity x)
    (seed : (476124821542906 : ℝ)/10^14 - 4795/1000 < x 10 / 10)
    (physical : (∀ r ∈ runA, ValidRow x r) ∨ (∀ r ∈ runB, ValidRow x r)) :
    -(37:ℝ)/1000000 < x 164 / 164 := by
  have start : -(startP : ℝ)/startQ < x 10 / ((10 : ℤ) : ℝ) := by
    norm_num [startP, startQ] at seed ⊢
    linarith
  rcases physical with a | b
  · exact propagate mono runA a 10 startP startQ (by decide) (by decide)
      (by norm_num [startQ]) start route_A.2.2
  · exact propagate mono runB b 10 startP startQ (by decide) (by decide)
      (by norm_num [startQ]) start route_B.2.2

theorem incoming_224 {x : ℤ → ℝ} (mono : MonotoneDensity x)
    (seed : (476124821542906 : ℝ)/10^14 - 4795/1000 < x 10 / 10)
    (physical : (∀ r ∈ runA, ValidRow x r) ∨ (∀ r ∈ runB, ValidRow x r)) :
    -(8288:ℝ)/1000000 < x 224 := by
  have h := handoff_164 mono seed physical
  have z := mono 164 224 (by decide) (by decide) (by decide) (by decide)
  norm_num at z
  linarith

end SpinTwo.Data
#print axioms SpinTwo.Data.handoff_164
#print axioms SpinTwo.Data.incoming_224
