import Haldane.Schedule

/-! Short blocks keep the kernel computations independent. The endpoints
are part of the type, so adjacent blocks must agree in all three entries. -/
namespace Haldane.Cert

def same (a b : Point) : Bool := decide (a.w = b.w ∧ a.p = b.p ∧ a.s = b.s)

def blockOK (cap : ℕ) (b : Point) : Point → List (Point × Link) → Bool
  | a, [] => same a b
  | a, (next, c) :: rest => linkOK cap a next c && blockOK cap b next rest

inductive Chain (cap : ℕ) : Point → Point → Prop where
  | refl (a : Point) : Chain cap a a
  | step {a b : Point} {c : Link} : linkOK cap a b c = true → Chain cap a b
  | trans {a b d : Point} : Chain cap a b → Chain cap b d → Chain cap a d

theorem checked_block {cap : ℕ} {a b : Point} (xs : List (Point × Link))
    (h : blockOK cap b a xs = true) : Chain cap a b := by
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
