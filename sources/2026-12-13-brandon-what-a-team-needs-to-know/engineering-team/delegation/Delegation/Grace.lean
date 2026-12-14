import Delegation.Upgrade

/-!
A grace period for a policy change. One message must be chosen before
the unseen arrivals. The recipient must be ready with the *state* of the
target monitor after any possible run of at least t new arrivals.
-/
namespace Delegation.Grace
open Thresholds Rolling Gap

def widen (K : Keys) := Join K (lower K)

def peel : (n : Nat) → Bits (n+1) → Bits n
  | 0,_ => ()
  | n+1,(h,x) => (h,peel n x)

def pad : (n : Nat) → Bits n → Bool → Bits (n+1)
  | 0,_,b => (b,())
  | n+1,(h,x),b => (h,pad n x b)

theorem inverse (n : Nat) (x : Bits n) (b : Bool) : peel n (pad n x b) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨_,x⟩ := x
    rw [pad,peel,ih]

theorem peel_shift (n : Nat) (x : Bits (n+1)) (b : Bool) :
    shift (n+1) x b = (b,peel n x) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    change Bool × Bits (n+1) at x
    obtain ⟨a,x⟩ := x
    rw [shift,peel,ih]

theorem commute (n : Nat) (x : Bits (n+1)) (es : List Bool) :
    peel n (after (n+1) x es) = after n (peel n x) es := by
  have one (y : Bits (n+1)) (b : Bool) :
      peel n (shift (n+1) y b) = shift n (peel n y) b := by
    cases n with
    | zero => rfl
    | succ n => rw [peel_shift,peel,peel_shift]
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    exact (ih (shift (n+1) x e)).trans (congrArg (fun z => after n z es) (one x e))

theorem appended (n : Nat) (x : Bits (n+1)) (es : List Bool) (b : Bool) :
    after (n+1) x (es ++ [b]) = (b,after n (peel n x) es) := by
  rw [← commute,← peel_shift]
  simp [after,List.foldl_append]

theorem both {n : Nat} {K : Keys} {x y : Bits n} :
    SameFor n (widen K) x y ↔ ∀ b : Bool, SameFor (n+1) K (b,x) (b,y) := by
  constructor
  · intro same b
    cases b
    · exact negative.mpr (fun i h => same i (by simp [widen,Join,h]))
    · exact positive.mpr (fun i h => same i (by simp [widen,Join,h]))
  · intro h i hi
    rcases Bool.or_eq_true_iff.mp hi with hit|hit
    · exact (negative.mp (h false)) i hit
    · exact (positive.mp (h true)) i hit

theorem reduces {n : Nat} {K : Keys} {x y : Bits (n+1)} (eq : SameFor (n+1) K x y) :
    SameFor n (widen K) (peel n x) (peel n y) := by
  apply both.mpr
  intro b
  rw [← peel_shift,← peel_shift]
  exact fun k hk => next (eq k hk) b

theorem padded {n : Nat} {K : Keys} {x y : Bits n} (eq : SameFor n (widen K) x y)
    (b : Bool) : SameFor (n+1) K (pad n x b) (pad n y b) := by
  induction n generalizing K with
  | zero => exact same_code.mp rfl
  | succ n ih =>
    by_cases on : active (n+1) (widen K) = true
    · change Bool × Bits n at x y
      obtain ⟨a,x⟩ := x
      obtain ⟨c,y⟩ := y
      have := head on eq
      subst c
      cases a
      · exact negative.mpr (ih (negative.mp eq))
      · exact positive.mpr (ih (K := lower K) (positive.mp eq))
    · apply irrelevant
      intro hit
      obtain ⟨k,lo,hi,m⟩ := active_iff.mp hit
      apply on
      apply active_iff.mpr
      by_cases small : k ≤ n+1
      · exact ⟨k,lo,small,by simp [widen,Join,m]⟩
      · exact ⟨n+1,by omega,by omega,by simp [widen,Join,lower,show n+1+1=k by omega,m]⟩

def Later (n : Nat) (K : Keys) (t : Nat) (x y : Bits n) :=
  ∀ es, t ≤ es.length → SameFor n K (after n x es) (after n y es)

variable {t n b : Nat} {K L : Keys}

theorem now {x y : Bits n} : Later n K 0 x y ↔ SameFor n K x y := by
  constructor
  · exact fun h => h [] (Nat.zero_le _)
  · intro eq es _
    induction es generalizing x y with
    | nil => exact eq
    | cons a es ih => exact ih (x := shift n x a) (y := shift n y a) (fun k hk => next (eq k hk) a) (Nat.zero_le _)

theorem step {x y : Bits (n+1)} :
    Later (n+1) K (t+1) x y ↔ Later n (widen K) t (peel n x) (peel n y) := by
  constructor
  · intro h es he
    apply both.mpr
    intro a
    rw [← appended,← appended]
    exact h _ (by simp; omega)
  · intro h es he
    have back := List.reverse_reverse es
    cases rev : es.reverse with
    | nil =>
      rw [rev,List.reverse_nil] at back
      rw [← back] at he
      simp at he
    | cons a rest =>
      rw [rev,List.reverse_cons] at back
      rw [← back,appended,appended]
      rw [← back,List.length_append,List.length_singleton] at he
      exact both.mp (h _ (by omega)) a

end Delegation.Grace
