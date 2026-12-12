import Haldane.Schedule

/-! Short blocks keep the kernel computations independent. The endpoints
are part of the type, so adjacent blocks must agree in all three entries. -/
namespace Haldane.Cert

def same (a b : Point) : Bool := decide (a.w = b.w ∧ a.p = b.p ∧ a.s = b.s)

def blockOK (cap beta : ℕ) (b : Point) : Point → List (Point × Link) → Bool
  | a, [] => same a b
  | a, (next, c) :: rest => linkOK cap beta a next c && blockOK cap beta b next rest

inductive Chain (cap beta : ℕ) : Point → Point → Prop where
  | refl (a : Point) : Chain cap beta a a
  | step {a b : Point} {c : Link} : linkOK cap beta a b c = true → Chain cap beta a b
  | trans {a b d : Point} : Chain cap beta a b → Chain cap beta b d → Chain cap beta a d

theorem checked_block {cap beta : ℕ} {a b : Point} (xs : List (Point × Link))
    (h : blockOK cap beta b a xs = true) : Chain cap beta a b := by
  induction xs generalizing a with
  | nil =>
    cases a
    cases b
    simp only [blockOK, same, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .refl _
  | cons x xs ih =>
    obtain ⟨n, c⟩ := x
    rw [blockOK, Bool.and_eq_true] at h
    exact .trans (.step h.1) (ih h.2)

end Haldane.Cert
