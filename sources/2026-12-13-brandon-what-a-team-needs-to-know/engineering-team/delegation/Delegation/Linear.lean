import Delegation.Risk
import Delegation.Sums

/-!
Linear prices versus hard resource caps. Even perfectly cooperative
optimization can miss the only design inside the caps. The discrepancy
in a violated coordinate approaches the full number of accounts.
-/
namespace Delegation.Linear
open Pareto Load

variable {k c s : Nat}

def bill (prices use : Cost k) :=
  total (List.finRange k) fun j => prices j * use j

def mass (prices : Cost k) := total (List.finRange k) prices

def spread (k c : Nat) : Cost k := fun _ => c
def focus (s : Nat) (i : Fin k) : Cost k := fun j => if i = j then s else 0

theorem common (prices : Cost k) (c : Nat) :
    bill prices (spread k c) = mass prices * c :=
  Sums.right _ _ _

theorem single (prices : Cost k) (s : Nat) (i : Fin k) :
    bill prices (focus s i) = prices i * s := by
  have eq : (fun j => prices j * focus s i j) =
      (fun j => if i = j then prices j * s else 0) := by
    funext j
    by_cases h : i = j <;> simp [focus,h]
  rw [bill,eq]
  exact Sums.spike (Counting.distinct_fin k) (Counting.all_fin i) (fun j => prices j * s)

theorem mixture (k s : Nat) (j : Fin k) :
    total (List.finRange k) (fun i => focus s i j) = s := by
  have eq : (fun i => focus s i j) = (fun i => if j = i then s else 0) := by
    funext i
    simp [focus,eq_comm]
  rw [eq]
  exact Sums.spike (Counting.distinct_fin k) (Counting.all_fin j) (fun _ => s)

theorem cheaper (prices : Cost k) (live : 0 < mass prices) (small : s < k*c) :
    ∃ i, bill prices (focus s i) < bill prices (spread k c) := by
  apply Classical.byContradiction
  intro no
  have le : total (List.finRange k) (fun _ => mass prices * c) ≤
      total (List.finRange k) (fun j => prices j * s) := by
    apply mono
    intro j _
    rw [← common,← single]
    exact Nat.le_of_not_gt (fun better => no ⟨j,better⟩)
  rw [Sums.constant,List.length_finRange,Sums.right,← Nat.mul_assoc,
    Nat.mul_comm k, Nat.mul_assoc] at le
  exact Nat.not_lt_of_le le (Nat.mul_lt_mul_of_pos_left small live)

theorem charge_mono (prices : Cost k) : Monotone (bill prices) :=
  fun _ _ le => mono (fun i _ => Nat.mul_le_mul_left _ (le i))

theorem capped {v : Cost k} (fit : Le v (spread k c)) :
    mass v ≤ k*c := by
  have le : mass v ≤ total (List.finRange k) (fun _ => c) := mono (fun i _ => fit i)
  rwa [Sums.constant,List.length_finRange] at le

/-- If a cap-feasible design exists, uniform prices guarantee no more
than k times the common allowance on any one coordinate. -/
theorem guarantee {X : Type} {feasible : X → Prop} {use : X → Cost k} {x y : X}
    (can : feasible y) (fit : Le (use y) (spread k c))
    (best : ∀ z, feasible z → mass (use x) ≤ mass (use z)) :
    Le (use x) (spread k (k*c)) :=
  fun i => Nat.le_trans (Sums.item _ (Counting.all_fin i)) (Nat.le_trans (best y can) (capped fit))

end Delegation.Linear
