import Delegation.Classes
import Delegation.Planner

/-!
Construct a shortest future edit sequence that exposes a bad merge
of two histories. Each iteration keeps existing tests and prepends
one edit to a test for successor states.
-/
namespace Delegation.Suffix
open Memory
variable {S E Y : Type}

structure Catalog (S E : Type) where
  states : List S
  events : List E
  allS : ∀ x, x ∈ states
  allE : ∀ e, e ∈ events

abbrev Tests (S E : Type) := S → S → Option (List E)
variable (t : Machine S E Y) (c : Catalog S E)

def Similar (d : Nat) (x y : S) :=
  ∀ us : List E, us.length ≤ d → response t x us = response t y us

def refine (old : Tests S E) (x y : S) : Option (List E) :=
  match old x y with
  | some us => some us
  | none => c.events.findSome? fun e =>
    (old (t.advance x e) (t.advance y e)).map (e::·)

variable [DecidableEq Y]

def witness : Nat → Tests S E
  | 0 => fun x y => if t.report x = t.report y then none else some []
  | k+1 => refine t c (witness k)

theorem none_iff (d : Nat) (x y : S) :
    witness t c d x y = none ↔ Similar t d x y := by
  induction d generalizing x y with
  | zero =>
    constructor
    · intro no es size
      have eq : t.report x = t.report y := by simpa [witness] using no
      cases es
      · exact eq
      · simp at size
    · intro same
      have eq : t.report x = t.report y := same [] (Nat.le_refl _)
      simp [witness,eq]
  | succ d ih =>
    rw [witness,refine]
    cases prior : witness t c d x y with
    | some us =>
      constructor
      · intro e; contradiction
      · intro same
        have := (ih x y).mpr (fun v le => same v (by omega))
        rw [prior] at this; contradiction
    | none =>
      simp only [List.findSome?_eq_none_iff,Option.map_eq_none']
      constructor
      · intro allFutures es size
        cases es with
        | nil => exact (ih x y).mp prior [] (Nat.zero_le _)
        | cons e tail =>
          exact (ih _ _).mp (allFutures e (c.allE e)) tail (Nat.le_of_succ_le_succ size)
      · intro h e _
        exact (ih _ _).mpr (fun tail le => h (e::tail) (Nat.succ_le_succ le))

theorem shortest {d : Nat} {x y : S} {es : List E} (hit : witness t c d x y = some es) :
    es.length ≤ d ∧ response t x es ≠ response t y es ∧
      ∀ us, response t x us ≠ response t y us → es.length ≤ us.length := by
  induction d generalizing x y es with
  | zero =>
    unfold witness at hit
    split at hit
    · contradiction
    · rename_i ne
      have eq := Option.some.inj hit
      subst es
      exact ⟨Nat.le_refl _,ne,fun _ _ => Nat.zero_le _⟩
  | succ d ih =>
    rw [witness,refine] at hit
    cases prior : witness t c d x y with
    | some us =>
      rw [prior] at hit
      have e := Option.some.inj hit
      subst us
      obtain ⟨le,rest⟩ := ih prior
      exact ⟨by omega,rest⟩
    | none =>
      rw [prior] at hit
      obtain ⟨e,_,sub⟩ := Planner.findSome_witness hit
      obtain ⟨tail,h,rfl⟩ := Option.map_eq_some'.mp sub
      obtain ⟨le,diff,_⟩ := ih h
      refine ⟨Nat.succ_le_succ le,diff,?_⟩
      intro other ne
      have long : ¬ other.length ≤ d := fun short => ne ((none_iff t c _ _ _).mp prior other short)
      rw [List.length_cons]
      omega

def relation (d : Nat) : Classes.Relation S where
  link x y := (witness t c d x y).isNone
  reflexive x := Option.isNone_iff_eq_none.mpr ((none_iff t c _ _ _).mpr (fun _ _ => rfl))
  symmetric := by
    intro x y h
    rw [Option.isNone_iff_eq_none,none_iff] at h ⊢
    exact fun us le => (h us le).symm
  transitive := by
    intro x y z h k
    rw [Option.isNone_iff_eq_none,none_iff] at h k ⊢
    exact fun us le => (h us le).trans (k us le)

theorem link (d : Nat) (x y : S) :
    (relation t c d).link x y = true ↔ Similar t d x y :=
  Option.isNone_iff_eq_none.trans (none_iff _ _ _ _ _)

theorem narrow (d : Nat) (x y : S) (h : (relation t c (d+1)).link x y = true) :
    (relation t c d).link x y = true :=
  (link _ _ _ _ _).mpr (fun es le => (link _ _ _ _ _).mp h es (by omega))

def classes (d : Nat) := Classes.reps (relation t c d) c.states

theorem nesting (d : Nat) : (classes t c d).Sublist (classes t c (d+1)) :=
  Classes.refine (narrow t c d) _

theorem stable {d : Nat} (eq : (classes t c d).length = (classes t c (d+1)).length)
    (x y : S) (same : Similar t d x y) : Equivalent t x y := by
  have stop := Classes.same_if_equal (narrow t c d) c.allS eq
  funext es
  induction es generalizing x y with
  | nil => exact same [] (Nat.zero_le _)
  | cons e es ih =>
    have old := (link t c d _ _).mpr same
    rw [stop] at old
    have h := (link _ _ _ _ _).mp old
    exact ih (t.advance x e) (t.advance y e) (fun vs le => h (e::vs) (Nat.succ_le_succ le))

end Delegation.Suffix
