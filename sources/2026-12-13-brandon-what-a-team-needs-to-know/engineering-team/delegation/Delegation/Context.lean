import Delegation.Difference
import Delegation.Storage

/-!
Translate a named finite product or service machine into a minimal
context table. Any of the states can occur at handoff. Every event
is defined everywhere. Make refusal or unavailability visible in
the state vocabulary if the observer can tell that it happened.
-/
namespace Delegation.Context
open Memory Suffix

structure State where
  name : String
  display : String
  targets : List String
  deriving Repr
structure Work where
  title : String
  states : List State
  events : List String
  deriving Repr

variable (w : Work)
abbrev S := Fin w.states.length
abbrev E := Fin w.events.length

def target (s : S w) (e : E w) : S w :=
  let label := (w.states.get s).targets[e.val]?.getD ""
  let i := (w.states.map State.name).idxOf label
  if h : i < w.states.length then ⟨i,h⟩ else s

def machine : Machine (S w) (E w) String :=
  ⟨target w,fun x => (w.states.get x).display⟩

def catalog : Catalog (S w) (E w) :=
  ⟨List.finRange _,List.finRange _,Counting.all_fin,Counting.all_fin⟩

def relation := cached (machine w) (catalog w)
def representatives := selected (machine w) (catalog w)
def write (s : S w) := Classes.label (relation w) s (representatives w)
def test : Tests (S w) (E w) := cell (matrix (machine w) (catalog w))
def actual := (representatives w).length

theorem safe_merge (x y : S w) :
    write w x = write w y ↔ Equivalent (machine w) x y := by
  let q := Classes.numbering (relation w) (machine w) _ x
    (catalog w).allS (cached_correct (machine w) (catalog w))
  exact q.same _ _

theorem separates (x y : S w) :
    test w x y = none ↔ write w x = write w y := by
  rw [test,fast,test_iff,safe_merge]

theorem exposes {x y : S w} {es : List (E w)} (h : test w x y = some es) :
    response (machine w) x es ≠ response (machine w) y es ∧
      ∀ us, response (machine w) x us ≠ response (machine w) y us → es.length ≤ us.length := by
  rw [test,fast] at h
  exact (shortest _ _ h).2

theorem minimum (s : S w) (m : Nat) :
    Size (machine w) m ↔ actual w ≤ m :=
  table_size (machine w) (catalog w) s m

theorem price (s : S w) (b : Nat) :
    Fits (machine w) b ↔ digits (actual w) ≤ b :=
  (table_number (machine w) (catalog w) s b).trans (digits_iff _ _).symm

def reduced (s : S w) :=
  via (machine w) (write w) (fun i => (representatives w)[i]?.getD s)

theorem initialized (s : S w) :
    Canonical (machine w) (write w) (reduced w s) := by
  let q := Classes.numbering (relation w) (machine w) _ s
    (catalog w).allS (cached_correct (machine w) (catalog w))
  exact q.optimum (encode := id) (decode := id) (fun _ _ => rfl)

theorem sufficient (s : S w) :
    Accurate (machine w) (write w) (reduced w s) :=
  canonical_accurate _ (initialized w s)

end Delegation.Context
