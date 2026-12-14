import Delegation.Distributed
import Delegation.Counting

/-! Finite private views, time per public bit and team-level permissions.
The same actor can choose a different local output in every terminal
transcript, as long as it is a function of that transcript and its view. -/
namespace Delegation.Crew
open Distributed

structure Role where
  name : String
  time : Nat
  cost : Nat
  deriving Repr

structure Scenario where
  name : String
  views : List String
  allow : List (List String)
  frequency : Nat
  deriving Repr

structure Brief where
  title : String
  deadline : Nat
  actors : List Role
  signals : List String
  actions : List String
  scenarios : List Scenario
  deriving Repr

variable (b : Brief)

abbrev Actor := Fin b.actors.length
abbrev Signal := Fin (max 1 b.signals.length)
abbrev Act := Fin (max 1 b.actions.length)
abbrev Policy := Protocol (Actor b) (Signal b) (Act b)

def catalog : Catalog (Actor b) (Signal b) (Act b) where
  workers := List.finRange _
  signals := List.finRange _
  acts := List.finRange _
  defaultAct := ⟨0,by omega⟩

theorem complete : Distributed.Complete (catalog b) :=
  ⟨Counting.all_fin,Counting.all_fin,Counting.all_fin⟩

def action (a : Act b) := b.actions[a.val]?.getD ""
def signal (v : Signal b) := b.signals[v.val]?.getD ""

def view (i : Actor b) (s : Scenario) : Signal b :=
  let ix := b.signals.idxOf (s.views[i.val]?.getD "")
  if h : ix < max 1 b.signals.length then ⟨ix,h⟩ else ⟨0,by omega⟩

def choices (f : Actor b → Act b) :=
  (catalog b).workers.map (fun i => action b (f i))

def task : Work Scenario (Actor b) (Signal b) (Act b) where
  view := view b
  joint s f := s.allow.contains (choices b f)
  extra i := (b.actors.get i).time - 1

def weights (x : Scenario) (i : Actor b) := x.frequency * (b.actors.get i).cost

def plan := allocate (task b) (catalog b) (weights b) b.scenarios b.deadline

theorem optimal {v : Nat} {p : Policy b} (hit : plan b = some (v,p)) :
    Delivers (task b) b.scenarios b.deadline p ∧
    burden (task b) (catalog b) (weights b) b.scenarios p = v ∧
    ∀ q, Delivers (task b) b.scenarios b.deadline q →
      v ≤ burden (task b) (catalog b) (weights b) b.scenarios q :=
  allocate_best _ _ (complete b) _ hit

theorem failure :
    plan b = none ↔ ¬ ∃ p, Delivers (task b) b.scenarios b.deadline p := by
  unfold plan allocate
  rw [Load.failure_iff _ _ (full _ _ (complete b))]
  simp only [reduction]

theorem allowed {v : Nat} {p : Policy b} (hit : plan b = some (v,p))
    {s : Scenario} (listed : s ∈ b.scenarios) :
    choices b (output (task b) s p) ∈ s.allow ∧ charge (task b) s p ≤ b.deadline := by
  have ok := (optimal b hit).1 s listed
  simpa [task] using ok

end Delegation.Crew
