import Delegation.CommonFuture

/-! Advancing a hidden counter makes a one-position ambiguity propagate.
Even if every individual suffix has a safe action, no state-based rule
may be independently reproducible at every age. -/
namespace Delegation.DriftingChoice
open CommonDecision CommonFuture Memory

variable (n : Nat)
abbrev State := Fin (n+3)
def tick (x : State n) (_ : Unit) : State n :=
  ⟨min (x.val+1) (n+2),by omega⟩
def read (_ : Unit) (x : State n) (o : Nat) := x.val - 1 = o
def need (x : State n) := x.val = 0
def ban (x : State n) := x.val = n+2

theorem after (x : State n) (us : List Unit) :
    (us.foldl (tick n) x).val = min (x.val + us.length) (n+2) := by
  induction us generalizing x with
  | nil => simp; omega
  | cons _ _ ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    simp only [tick]
    omega

def fresh : Machine Bool Unit Bool :=
  ⟨fun _ _ => false,id⟩

/-- One memory bit, set only at handoff. Give the same physical state
different permissible answers depending on how it was reached. -/
theorem transient (x : State n) (o : Nat) (r : read n () x o) (us : List Unit) :
    (need n (us.foldl (tick n) x) → response fresh (decide (o = 0)) us = true) ∧
    (ban n (us.foldl (tick n) x) → response fresh (decide (o = 0)) us = false) := by
  unfold need ban
  rw [after]
  unfold read at r
  cases us with
  | nil =>
    simp [response,fresh]
    omega
  | cons a us =>
    have stay (xs : List Unit) : (xs.foldl fresh.advance false) = false := by
      induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
    change (_ → response fresh false us = true) ∧ (_ → response fresh false us = false)
    simp only [response,stay,List.length_cons]
    exact ⟨fun h => by omega,fun _ => rfl⟩

def pos (i : Nat) (h : i ≤ n+2) : State n := ⟨i,by omega⟩

theorem adjacent (i : Nat) (h : i < n+2) :
    Inherited (tick n) (read n) (pos n i (by omega)) (pos n (i+1) h) := by
  refine ⟨(),pos n 0 (by omega),pos n 1 (by omega),⟨0,rfl,rfl⟩,List.replicate i (),?_,?_⟩
  · apply Fin.ext; rw [after,List.length_replicate]; simp only [pos]; omega
  · apply Fin.ext; rw [after,List.length_replicate]; simp only [pos]; omega

theorem short (x y : State n) (h : Inherited (tick n) (read n) x y) :
    y.val ≤ x.val+1 := by
  obtain ⟨_,a,b,⟨o,left,right⟩,us,rfl,rfl⟩ := h
  unfold read at left right
  rw [after,after]
  omega

theorem forced (p : State n → Bool) (ok : Shared (Inherited (tick n) (read n)) p)
    (i : Nat) (h : i ≤ n+2) : p (pos n i h) = p (pos n 0 (by omega)) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (ok _ _ (adjacent n i h)).symm.trans (ih (by omega))

theorem impossible :
    ¬∃ p, Legal (need n) (ban n) p ∧ ∀ i, Identifies ⟨tick n,p⟩ (read n i) := by
  rintro ⟨p,legal,reader⟩
  have h := forced n p ((inherited_iff _ _ _).mp reader) (n+2) (by omega)
  exact Bool.false_ne_true ((legal.2 (pos n (n+2) (by omega)) rfl).symm.trans (h.trans (legal.1 (pos n 0 (by omega)) rfl)))

/-- The first n+1 distinct ages still permit a state-based solution. -/
theorem shortHorizon :
    ∃ p, Legal (need n) (ban n) p ∧ ∀ x y o, read n () x o → read n () y o →
      ∀ es : List Unit, es.length ≤ n → p (es.foldl (tick n) x) = p (es.foldl (tick n) y) := by
  refine ⟨fun x => decide (x.val < n+2),⟨?_,?_⟩,?_⟩
  · intro x hx; exact decide_eq_true (by unfold need at hx; omega)
  · intro x hx; exact decide_eq_false (by unfold ban at hx; omega)
  intro x y o a b es le
  unfold read at a b
  dsimp only
  rw [after,after,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

end Delegation.DriftingChoice
