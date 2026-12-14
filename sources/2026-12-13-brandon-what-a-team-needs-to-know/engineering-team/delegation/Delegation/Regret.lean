import Delegation.Review

namespace Delegation.Review
open Planner Acquire Status Probe

/-- A one-shot distribution, weighted by positive integer multiplicities.
Policy correctness is still required on *all six* cases. -/
def weighted (n h : Nat) (p : Workflow) : Nat :=
  n * price (task h) (lost,false) p + price (task h) (partialSave,false) p

theorem selective_charge (n h : Nat) : weighted n h selective = n + (h+3) := by
  simp [weighted,selective,price,task,fee,read]
  omega

/-- There is no uniform constant-factor guarantee for expected cost from
optimizing maximum time. We vary both the price and the distribution.
The competing correct workflow needs only one extra worst-case unit. -/
theorem unbounded_regret (k : Nat) (p : Workflow)
    (best : Works (task (2*k)) worlds (2*k+2) p) :
    k * weighted (2*k+3) (2*k) selective < weighted (2*k+3) (2*k) p := by
  let n := 2*k+3
  have asked : ∀ w, 2*k+1 ≤ price (task (2*k)) w p := by
    intro w
    obtain ⟨l,r,rfl⟩ := fastest_must_ask_first best
    simp only [price]
    exact Nat.le_add_right _ _
  rw [selective_charge]
  change k * (n + n) < n * price _ _ p + _
  calc
    k * (n+n) = n * (2*k) := by rw [Nat.mul_add, Nat.mul_comm k n, Nat.mul_comm 2 k,
      ← Nat.mul_assoc, Nat.mul_two]
    _ < n * price (task (2*k)) (lost,false) p :=
      Nat.mul_lt_mul_of_pos_left (asked _) (Nat.zero_lt_succ _)
    _ ≤ _ := Nat.le_add_right _ _

/-- The extra cost for interrupting no clear-cut case can shrink to any
prescribed positive fraction 1/k of the old worst case. -/
theorem relative_slack (k : Nat) :
    k * ((k+3)-(k+2)) ≤ k+2 := by
  have h : (k+3)-(k+2) = 1 := by omega
  rw [h,Nat.mul_one]
  omega

end Delegation.Review
