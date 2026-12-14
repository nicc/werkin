import Delegation.Brief
import Delegation.Crew

/-!
Recheck a printed workflow against the typed problem by reducing the planner
inside Lean. Labels on the public tree and every private rule table are
included. An infeasible receipt certifies a negative existential.
-/
namespace Delegation.Receipt
open Planner

abbrev Public := Nat × List String × List (Plan String String)

def showPublic (w : Brief.Work) : Brief.Workflow w → Plan String String
  | .stop a => .stop (w.actions.get a)
  | .ask q l r => .ask (w.probes.get q).name (showPublic w l) (showPublic w r)

def publish (w : Brief.Work) : Option Public :=
  (Brief.plan w).map (fun (v,d,ps) =>
    (v,(Brief.bought w d).map Brief.Artifact.name,ps.map (showPublic w)))

def PublicGood (w : Brief.Work) : Option Public → Prop
  | none => ¬ ∃ v d ps, Portfolio.feasible (Brief.study w) v (d,ps)
  | some (v,names,printed) =>
    ∃ d ps, (Brief.bought w d).map Brief.Artifact.name = names ∧
      ps.map (showPublic w) = printed ∧ ps.length = w.jobs.length ∧
      Portfolio.feasible (Brief.study w) v (d,ps) ∧
      ∀ u other, Portfolio.feasible (Brief.study w) u other → v ≤ u

theorem check_public (w : Brief.Work) (record : Option Public)
    (equal : publish w = record) : PublicGood w record := by
  subst record
  unfold publish
  cases hit : Brief.plan w with
  | none => exact (Brief.failure w).mp hit
  | some value =>
    obtain ⟨v,d,ps⟩ := value
    exact ⟨d,ps,rfl,rfl,Brief.optimum w hit⟩

abbrev Instructions := Plan (String × List Bool) (List (List String))
abbrev Private := Nat × Instructions

/-- Rows follow actor order. Columns follow signal order, including
unreachable values. The next bit function is given in signal order. -/
def showPrivate (b : Crew.Brief) : Crew.Policy b → Instructions
  | .stop table => .stop ((Crew.catalog b).workers.map fun i =>
      (Crew.catalog b).signals.map fun x => Crew.action b (table i x))
  | .ask q l r => .ask ((b.actors.get q.1).name,(Crew.catalog b).signals.map q.2)
      (showPrivate b l) (showPrivate b r)

def train (b : Crew.Brief) : Option Private :=
  (Crew.plan b).map (fun (v,p) => (v,showPrivate b p))

def PrivateGood (b : Crew.Brief) : Option Private → Prop
  | none => ¬ ∃ p, Distributed.Delivers (Crew.task b) b.scenarios b.deadline p
  | some (v,printed) =>
    ∃ p, showPrivate b p = printed ∧
      Distributed.Delivers (Crew.task b) b.scenarios b.deadline p ∧
      Distributed.burden (Crew.task b) (Crew.catalog b) (Crew.weights b) b.scenarios p = v ∧
      ∀ q, Distributed.Delivers (Crew.task b) b.scenarios b.deadline q →
        v ≤ Distributed.burden (Crew.task b) (Crew.catalog b) (Crew.weights b) b.scenarios q

theorem check_private (b : Crew.Brief) (record : Option Private)
    (equal : train b = record) : PrivateGood b record := by
  subst record
  unfold train
  cases hit : Crew.plan b with
  | none => exact (Crew.failure b).mp hit
  | some value =>
    obtain ⟨v,p⟩ := value
    exact ⟨p,rfl,Crew.optimal b hit⟩

end Delegation.Receipt
