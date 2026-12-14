import Delegation.Acquire

/-! Trace arguments can certify lower bounds without enumerating trees. -/
namespace Delegation.Acquire
open Planner
variable {W Q A : Type} (t : Task W Q A)

theorem price_eq_trace (w : W) (p : Plan Q A) :
    price t w p = ((trace t w p).map (fee t)).sum := by
  induction p with
  | stop a => simp [price,trace]
  | ask q l r hl hr => cases h : t.read q w <;> simp [price,trace,h,hl,hr]

/-- Matching answers along the single realized path force the same path
and output. No global agreement assumption is needed. -/
theorem same_path {x y : W} {p : Plan Q A}
    (agree : ∀ q, q ∈ trace t x p → t.read q x = t.read q y) :
    trace t x p = trace t y p ∧ action t x p = action t y p := by
  induction p with
  | stop a => exact ⟨rfl,rfl⟩
  | ask q l r il ir =>
    have eq := agree q (by simp [trace])
    cases ans : t.read q x
    · have sub := il (fun k hk => agree k (by simp [trace,ans,hk]))
      simp [action, trace, ← eq, ans, sub.1, sub.2]
    · have sub := ir (fun k hk => agree k (by simp [trace,ans,hk]))
      simp [action, trace, ← eq, ans, sub.1, sub.2]

/-- A task-specific witness that a particular read is indispensable. -/
theorem must_read {x y : W} {p : Plan Q A} {k : Q}
    (diff : action t x p ≠ action t y p)
    (only : ∀ q, q ≠ k → t.read q x = t.read q y) :
    k ∈ trace t x p := by
  apply Classical.byContradiction
  intro absent
  apply diff
  exact (same_path t (fun q hq => only q (fun eq => absent (eq ▸ hq)))).2

theorem fee_lower {k : Q} {xs : List Q} (h : k ∈ xs) :
    fee t k ≤ (xs.map (fee t)).sum := by
  induction xs with
  | nil => simp at h
  | cons q xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with e|h'
    · rw [e]; omega
    · have := ih h'; omega

theorem two_lower {i j : Q} {xs : List Q} (ne : i ≠ j) (hi : i ∈ xs) (hj : j ∈ xs) :
    fee t i + fee t j ≤ (xs.map (fee t)).sum := by
  induction xs with
  | nil => simp at hi
  | cons q xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with e|hi'
    · have hx : j ∈ xs := (List.mem_cons.mp hj).resolve_left (by exact fun h => ne (e.trans h.symm))
      have := fee_lower t hx
      rw [e]
      omega
    · rcases List.mem_cons.mp hj with f|hj'
      · have := fee_lower t hi'
        rw [f]
        omega
      · have := ih hi' hj'
        omega

theorem price_two {i j : Q} {p : Plan Q A} {x : W} (ne : i ≠ j)
    (hi : i ∈ trace t x p) (hj : j ∈ trace t x p) :
    fee t i + fee t j ≤ price t x p := by
  rw [price_eq_trace]
  exact two_lower t ne hi hj

/-- A non-informative first query adds its full cost on that path. -/
theorem price_extra {i j k : Q} {l r : Plan Q A} {x : W}
    (ne : i ≠ j) (ni : i ≠ k) (nj : j ≠ k)
    (hi : i ∈ trace t x (.ask k l r)) (hj : j ∈ trace t x (.ask k l r)) :
    fee t k + (fee t i + fee t j) ≤ price t x (.ask k l r) := by
  rw [price_eq_trace]
  simp only [trace,List.map_cons,List.sum_cons] at *
  exact Nat.add_le_add_left (two_lower t ne ((List.mem_cons.mp hi).resolve_left ni)
    ((List.mem_cons.mp hj).resolve_left nj)) _

end Delegation.Acquire
