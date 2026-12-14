import Delegation.Portfolio
import Delegation.Tables
import Delegation.Counting

/-!
An executable surface for the static synthesis theory. Priced artifacts
are selected together, once. An adaptive probe may require multiple
artifacts. Jobs share a catalog, pay independent run costs and may
have different hard deadlines and different acceptable actions.
-/
namespace Delegation.Brief
open Planner Portfolio

structure Artifact where
  name : String
  build : Nat
  deriving Repr

structure Probe where
  name : String
  actor : String
  time : Nat
  cost : Nat
  requires : List String
  deriving Repr

structure Scenario where
  name : String
  answers : List Bool
  allow : List String
  frequency : Nat
  deriving Repr

structure Duty where
  name : String
  deadline : Nat
  scenarios : List Scenario
  deriving Repr

structure Work where
  title : String
  artifacts : List Artifact
  probes : List Probe
  actions : List String
  jobs : List Duty
  deriving Repr

variable (w : Work)

abbrev D := Fin w.artifacts.length → Bool
abbrev Q := Fin w.probes.length
abbrev A := Fin w.actions.length
abbrev Workflow := Plan (Q w) (A w)

def options : List (D w) :=
  Tables.enum [false,true] false (List.finRange w.artifacts.length)

theorem all_designs (d : D w) : d ∈ options w :=
  Tables.all_functions _ Counting.all_fin (fun a => by cases a <;> simp) d

def bought (d : D w) :=
  ((List.finRange w.artifacts.length).filter d).map (fun i => w.artifacts.get i)

def usable (d : D w) (q : Q w) :=
  (w.probes.get q).requires.all (fun k => ((bought w d).map Artifact.name).contains k)

def price (d : D w) := ((bought w d).map Artifact.build).sum

def task : Acquire.Task Scenario (Q w) (A w) where
  actions := List.finRange _
  probes := List.finRange _
  ok x a := x.allow.contains (w.actions.get a)
  read q x := x.answers[q.val]?.getD false
  extra q := (w.probes.get q).time - 1

def base (duty : Duty) : Job Scenario (Q w) (A w) where
  task := task w
  cases := duty.scenarios
  deadline := duty.deadline
  charge x q := x.frequency * (w.probes.get q).cost

def study : Study (D w) Duty Scenario (Q w) (A w) where
  designs := options w
  upfront := price w
  workload := w.jobs
  job d j := restrict (base w j) (usable w d)

theorem complete : Complete (study w) :=
  fun _ _ => restrict_full _ _ ⟨Counting.all_fin,Counting.all_fin⟩

def plan := design (study w)

theorem optimum {v : Nat} {d : D w} {ps : List (Workflow w)}
    (hit : plan w = some (v,d,ps)) :
    ps.length = w.jobs.length ∧ feasible (study w) v (d,ps) ∧
    (∀ u other, feasible (study w) u other → v ≤ u) := by
  have proof := Optimization.least (design_exact _ (complete w)) hit
  exact ⟨(chosen _ (complete w) hit).2.1,proof⟩

theorem failure :
    plan w = none ↔ ¬ ∃ v d ps, feasible (study w) v (d,ps) := by
  rw [plan,impossible _ (complete w)]
  constructor
  · rintro h ⟨v,d,ps,ok⟩
    exact h ⟨v,_,ok⟩
  · rintro h ⟨v,⟨d,ps⟩,ok⟩
    exact h ⟨v,d,ps,ok⟩

theorem uses_bought {v : Nat} {d : D w} {ps : List (Workflow w)}
    (hit : plan w = some (v,d,ps)) {j : Duty} {p : Workflow w} (pair : (j,p) ∈ w.jobs.zip ps)
    {x : Scenario} (row : x ∈ j.scenarios) {q : Q w}
    (ran : q ∈ Acquire.trace (task w) x p) {name : String}
    (needed : name ∈ (w.probes.get q).requires) :
    name ∈ (bought w d).map Artifact.name := by
  have planOk := (chosen _ (complete w) hit).2.2.1 j p pair x row
  have active := ((restriction (base w j) (usable w d) p x _ (Nat.le_refl _)).mp planOk.2).2 q ran
  have present := List.all_eq_true.mp active name needed
  simpa using present

end Delegation.Brief
