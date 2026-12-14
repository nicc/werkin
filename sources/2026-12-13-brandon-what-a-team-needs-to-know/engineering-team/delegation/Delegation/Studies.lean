import Delegation.Brief
import Delegation.Crew

/-! Concrete executions. These fixtures also run through the JSON tool.
Inputs use controlled examples, with no production data or personal details. -/
namespace Delegation.Studies

def investments : List Brief.Artifact :=
  [⟨"stable scenario keys",5⟩,⟨"replay adapter",6⟩]

def checks : List Brief.Probe :=
  [⟨"manual inspection","owner",4,4,[]⟩,
   ⟨"replay assertion","agent",1,0,["stable scenario keys","replay adapter"]⟩]

def duty (label : String) : Brief.Duty :=
  ⟨label,4,[⟨"broken",[false,false],["hold"],1⟩,
    ⟨"intact",[true,true],["release"],1⟩]⟩

def study (jobs : List String) : Brief.Work :=
  ⟨"Shared replay investment",investments,checks,["hold","release"],jobs.map duty⟩

def verdict (w : Brief.Work) :=
  (Brief.plan w).map (fun (v,d,_) => (v,(Brief.bought w d).map Brief.Artifact.name))

def one := study ["device migration"]
def two := study ["device migration","restart after sync"]

theorem single : verdict one = some (8,[]) := by decide
theorem shared : verdict two = some (11,["stable scenario keys","replay adapter"]) := by decide

def joint (ready consent : Bool) (both : Bool) : List (List String) :=
  let decision := if ready && consent then "release" else "hold"
  [[if both then decision else "hold",decision]]

def review (d : Nat) (both : Bool) : Crew.Brief :=
  let name := fun (b : Bool) => if b then "yes" else "no"
  let event := fun (x y : Bool) =>
    Crew.Scenario.mk ("ready " ++ name x ++ " · consent " ++ name y) [name x,name y]
      (joint x y both) (if x then 1 else 9)
  ⟨"Editorial approval with private inputs",d,[⟨"editor",1,0⟩,⟨"owner",3,1⟩],
   ["no","yes"],["hold","release"],
   [event false false,event false true,event true false,event true true]⟩

def teamCost (b : Crew.Brief) := (Crew.plan b).map Prod.fst

set_option maxHeartbeats 2000000 in
theorem handshake :
    teamCost (review 3 true) = none ∧ teamCost (review 4 true) = some 2 ∧
      teamCost (review 1 false) = some 0 := by decide

theorem fails_in_three : ¬ ∃ p,
    Distributed.Delivers (Crew.task (review 3 true)) (review 3 true).scenarios 3 p := by
  apply (Crew.failure (review 3 true)).mp
  have no := handshake.1
  unfold teamCost at no
  cases h : Crew.plan (review 3 true) with
  | none => rfl
  | some pair => rw [h] at no; contradiction

theorem minimum_four :
    let b := review 4 true
    ∃ p, Distributed.Delivers (Crew.task b) b.scenarios 4 p ∧
      Distributed.burden (Crew.task b) (Crew.catalog b) (Crew.weights b) b.scenarios p = 2 ∧
      ∀ q, Distributed.Delivers (Crew.task b) b.scenarios 4 q →
        2 ≤ Distributed.burden (Crew.task b) (Crew.catalog b) (Crew.weights b) b.scenarios q := by
  intro b
  have value : teamCost b = some 2 := handshake.2.1
  unfold teamCost at value
  cases out : Crew.plan b with
  | none => rw [out] at value; contradiction
  | some pair =>
    obtain ⟨v,p⟩ := pair
    rw [out] at value
    have eq : v = 2 := Option.some.inj value
    subst v
    exact ⟨p,Crew.optimal b out⟩

end Delegation.Studies
