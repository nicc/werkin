import Delegation.Accounts
import Delegation.Crew

/-!
Multiobjective planning with genuinely private participants. An account
can use a different workload and a different price per speaker. For
maximum accounts, each path counts, independent of frequency.
-/
namespace Delegation.Board
open Accounts Distributed Pareto

structure Meter where
  name : String
  peak : Bool
  charges : List Nat
  frequencies : List Nat
  deriving Repr

structure Work where
  team : Crew.Brief
  meters : List Meter
  caps : List Nat
  deriving Repr

variable (w : Work)
abbrev Axis := Fin w.meters.length
abbrev Plan := Crew.Policy w.team
abbrev Scores := Cost w.meters.length

def actorCharge (m : Meter) (i : Crew.Actor w.team) := m.charges[i.val]?.getD 0

def weight (m : Meter) (x : Crew.Scenario) :=
  let i := (w.team.scenarios.map Crew.Scenario.name).idxOf x.name
  m.frequencies[i]?.getD 0

def account (j : Axis w) : Account Crew.Scenario (Send (Crew.Actor w.team) (Crew.Signal w.team)) :=
  let m := w.meters.get j
  if m.peak then .peak (fun q => actorCharge w m q.1)
  else .sum (fun x q => weight w m x * actorCharge w m q.1)

def job := compile (Crew.task w.team) (Crew.catalog w.team)

def score (p : Plan w) : Scores w :=
  fun i => value (job w) w.team.scenarios p (account w i)

def valid (p : Plan w) := Delivers (Crew.task w.team) w.team.scenarios w.team.deadline p

def goal : Goal w.meters.length (Plan w) :=
  fun z => valid w z.2 ∧ z.1 = score w z.2

def cap : Scores w := fun i => w.caps[i.val]?.getD 0
def plans := solve (job w) (account w) w.team.scenarios w.team.deadline

theorem frontier : Frontier (goal w) (plans w) := by
  have spec := Accounts.frontier (job w) (account w) w.team.scenarios w.team.deadline
    (full _ _ (Crew.complete w.team))
  have same : goal w = Accounts.goal (job w) (account w) w.team.scenarios w.team.deadline := by
    funext z
    apply propext
    unfold goal Accounts.goal valid job
    rw [reduction]
    exact and_congr_right (fun _ => ⟨fun eq i => congrFun eq i,fun h => funext h⟩)
  rw [same]
  exact spec

theorem exact (v : Scores w) :
    Efficient (goal w) v ↔ ∃ p, (v,p) ∈ plans w :=
  exact_values (frontier w) v

theorem possible :
    (∃ p, valid w p ∧ Le (score w p) (cap w)) ↔
    (plans w).any (fun z => eligible (cap w) z.1) = true := by
  rw [List.any_eq_true]
  simp only [eligible,decide_eq_true_eq]
  rw [← budget (frontier w)]
  constructor
  · exact fun ⟨p,ok,under⟩ => ⟨(_,p),⟨ok,rfl⟩,under⟩
  · rintro ⟨⟨v,p⟩,⟨ok,eq⟩,under⟩
    exact ⟨p,ok,eq ▸ under⟩

def compromise := robust (plans w)

theorem minimax {v : Nat} {u : Scores w} {p : Plan w}
    (hit : compromise w = some (v,u,p)) :
    valid w p ∧ score w p = u ∧
    (∀ q, valid w q → ∀ i, u i ≤ score w q i + v) ∧
    ∀ r, r < v → ∀ q, valid w q → ∃ other, valid w other ∧ ∃ i,
      score w other i + r < score w q i := by
  obtain ⟨⟨ok,eq⟩,better,hard⟩ := Pareto.minimax (frontier w) hit
  refine ⟨ok,eq.symm,fun q good => better (score w q,q) ⟨good,rfl⟩,?_⟩
  intro r small q good
  obtain ⟨z,⟨validZ,eqZ⟩,i,low⟩ := hard r small (score w q,q) ⟨good,rfl⟩
  exact ⟨z.2,validZ,i,by rw [← eqZ]; exact low⟩

end Delegation.Board
