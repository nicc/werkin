import Delegation.Regret
import Delegation.Load

/-! Same problem, same humans and devices, different service target.
The response function is computed, then its minimality follows by theorem. -/
namespace Delegation.Review
open Planner Acquire Probe Status

def interrupt (_ : World) (q : Probe) : Nat := if q == human then 1 else 0

def protocol (deadline : Nat) :=
  Load.synthesize (task 4) interrupt worlds deadline

theorem outputs :
    protocol 5 = none ∧ protocol 6 = some (6,fastest) ∧ protocol 7 = some (2,selective) := by
  decide

theorem six_best (p : Workflow) (h : Works (task 4) worlds 6 p) :
    6 ≤ Load.cost (task 4) interrupt worlds p :=
  (Load.optimal (task 4) interrupt (full 4) outputs.2.1).2.2 p h

theorem seven_best (p : Workflow) (h : Works (task 4) worlds 7 p) :
    2 ≤ Load.cost (task 4) interrupt worlds p :=
  (Load.optimal (task 4) interrupt (full 4) outputs.2.2).2.2 p h

/-- Charge per case may differ. Selective is pointwise optimal for the
number of interruptions, regardless of how the cases are weighted. -/
def burden (weights : World → Nat) (w : World) (q : Probe) : Nat :=
  if q == human then weights w else 0

theorem selective_least (weights : World → Nat) {h : Nat} {p : Workflow}
    (ok : Correct h p) (ws : List World) :
    Load.cost (task h) (burden weights) ws selective ≤ Load.cost (task h) (burden weights) ws p := by
  apply Load.mono
  rintro ⟨s,pref⟩ _
  have cheap : [human].Sublist (trace (task h) (partialSave,pref) p) :=
    List.singleton_sublist.mpr (partial_needs_human ok pref)
  have one := Load.sublist (burden weights (partialSave,pref)) cheap
  cases s
  · exact Nat.zero_le _
  · simpa [Load.path,Load.total,selective,trace,task,read,burden] using one
  · exact Nat.zero_le _

end Delegation.Review
