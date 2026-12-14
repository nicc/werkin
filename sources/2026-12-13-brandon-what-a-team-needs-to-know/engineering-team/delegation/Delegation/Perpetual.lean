import Delegation.Attractor

/-!
When nontermination is acceptable the team may only need to maintain
a constraint forever. The opponent decides every reply. A history
strategy can condition on every past bit. It may halt legally at any
time. A single finite controller suffices at all winnable states.
-/
namespace Delegation.Attractor
open Planner Iteration
variable {S Q A : Type} (g : Game S Q A)

abbrev Policy (Q A : Type) := List Bool → Option (A ⊕ Q)
abbrev Control (S Q A : Type) := S → Option (A ⊕ Q)

def tail (p : Policy Q A) (b : Bool) : Policy Q A := fun bs => p (b::bs)

def Safe : Nat → S → Policy Q A → Prop
  | 0, _, _ => True
  | n+1, s, p =>
    (∃ a, p [] = some (.inl a) ∧ a ∈ g.terminal s) ∨
    (∃ q, p [] = some (.inr q) ∧ q ∈ g.moves s ∧
      Safe n (g.next s q false) (tail p false) ∧ Safe n (g.next s q true) (tail p true))

def Forever (s : S) (p : Policy Q A) := ∀ n, Safe g n s p

def operate (c : Control S Q A) (s : S) : Policy Q A
  | [] => c s
  | b::bs =>
    match c s with
    | some (.inr q) => operate c (g.next s q b) bs
    | _ => none

theorem branch {c : Control S Q A} {s : S} {q : Q} (speech : c s = some (.inr q)) (b : Bool) :
    tail (operate g c s) b = operate g c (g.next s q b) := by
  funext bs
  simp [tail,operate,speech]

theorem safety_bound {n : Nat} {s : S} {p : Policy Q A} (ok : Safe g n s p) :
    stage g true n s = true := by
  induction n generalizing s p with
  | zero => rfl
  | succ n ih =>
    apply (progress g).mpr
    rcases ok with ⟨a,_,ha⟩|⟨q,_,hq,l,r⟩
    · exact .inl ⟨_,ha⟩
    · exact .inr ⟨q,hq,ih l,ih r⟩

/-- Any post-fixed family of public states yields a stationary policy. -/
theorem invariant {f : S → Bool} (keep : Sub f (advance g f)) {s : S} (within : f s = true) :
    Forever g s (operate g (choose g f) s) := by
  intro n
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rcases picks g (keep s within) with ⟨a,eq,ha⟩|⟨q,eq,hq,l,r⟩
    · exact .inl ⟨a,eq,ha⟩
    · refine .inr ⟨q,eq,hq,?_,?_⟩
      · rw [branch g eq]; exact ih l
      · rw [branch g eq]; exact ih r

def sustain (size : Nat) : Control S Q A := choose g (stage g true size)

/-- One finite horizon suffices for perpetual safety. Different
histories may produce different local data, provided these are part
of the modeled state. -/
theorem perpetual {tests : List S} (cover : Separates tests (stage g true)) (s : S) :
    (∃ p, Safe g tests.length s p) ↔ Forever g s (operate g (sustain g tests.length) s) := by
  constructor
  · rintro ⟨p,safe⟩
    apply invariant g _ (safety_bound g safe)
    rw [← fixed g cover]
    exact fun _ h => h
  · exact fun ok => ⟨_,ok _⟩

theorem forever_iff {tests : List S} (cover : Separates tests (stage g true)) (s : S) :
    (∃ p, Forever g s p) ↔ stage g true tests.length s = true := by
  constructor
  · exact fun ⟨p,ok⟩ => safety_bound g (ok _)
  · intro h
    refine ⟨_,invariant g ?_ h⟩
    rw [← fixed g cover]
    exact fun _ h => h

/-- Safety and completion coincide only with additional progress
conditions. This service can always run and can never sign off. -/
def loop : Game Unit Unit Unit where
  terminal _ := []
  moves _ := [()]
  next _ _ _ := ()

theorem safe_without_delivery :
    (∃ p, Forever loop () p) ∧ ¬ ∃ p, Valid loop () p := by
  constructor
  · exact ⟨_,invariant loop (f := fun _ => true) (fun _ _ => rfl) rfl⟩
  · rintro ⟨p,h⟩
    have falseHit := forced loop (f := fun _ => false) (fun s => by simp [loop,advance,good]) h
    contradiction

end Delegation.Attractor
