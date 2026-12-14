import Delegation.Counting
import Delegation.OnRamp

/-!
A named input for executing the verified diagnosis and scheduling
routines. The incumbent order is the input order. The optimization
uses the smallest common increase if the requested targets conflict.
-/
namespace Delegation.CheckOrder
open Detection Completion Lottery

structure Check where
  name : String
  time : Nat
  target : Nat
  deriving Repr

structure Brief where
  title : String
  denominator : Nat
  checks : List Check
  includeOrders : Bool
  preserveOrder : Bool
  deriving Repr

variable (b : Brief)
abbrev CheckId := Fin b.checks.length

def list := List.finRange b.checks.length
def name (i : CheckId b) := (b.checks.get i).name
def original (i : CheckId b) := (b.checks.get i).target
def suite : Suite (CheckId b) := ⟨fun i => (b.checks.get i).time,b.denominator⟩
def change := TargetGroups.delay (suite b) (list b) (original b)
def target := TargetGroups.raise (original b) (change b)
def allowance := budget (suite b) (target b)
def issue := TargetGroups.contradiction (suite b) (list b) (original b)
def quota := Quota.maximum (suite b) (list b) (allowance b) (list b)
def draw := if b.preserveOrder then Quota.ramp (suite b) (list b) (allowance b) (list b)
  else Completion.build (suite b) b.checks.length (list b) (allowance b)
def cuts := (TargetGroups.groups (list b) (target b)).filter
  (fun xs => decide (Load.total xs (allowance b) = need (suite b) xs))

def Positive := ∀ i, 0 < (suite b).time i

theorem tight (pos : Positive b) (d : Nat) :
    (∃ l, Fair (suite b) (list b) (TargetGroups.raise (original b) d) l) ↔ change b ≤ d :=
  TargetGroups.uniform _ pos (Counting.distinct_fin _) _ _

theorem achievable (pos : Positive b) : Legal (suite b) (list b) (allowance b) := by
  obtain ⟨_,fair⟩ := (tight b pos _).mpr (Nat.le_refl _)
  exact required _ fair

theorem ready (pos : Positive b) : Meets (suite b) (list b) (allowance b) (draw b) := by
  have clean := Counting.distinct_fin b.checks.length
  rw [draw]
  split
  · exact Quota.deployed _ clean (.refl _) (achievable b pos)
  · exact assembled _ (by simp [list]) clean (achievable b pos)

theorem succeeds (pos : Positive b) :
    Fair (suite b) (list b) (target b) (transform (draw b) plan) ∧
    Deadline (suite b) (transform (draw b) plan) (duration (suite b) (list b)) :=
  ordered _ (fun i _ => pos i) (ready b pos)

theorem maximum (pos : Positive b) (keep : b.preserveOrder = true) :
    (quota b).den * Quota.count (list b) (draw b) = (quota b).num * size (draw b) := by
  rw [draw,if_pos keep]
  exact Quota.optimal _ (Counting.distinct_fin _) (.refl _) (achievable b pos)

theorem no_more (pos : Positive b) {l : Deck (CheckId b)}
    (ok : Meets (suite b) (list b) (allowance b) l) :
    (quota b).den * Quota.count (list b) l ≤ (quota b).num * size l :=
  Quota.best_share _ (Counting.distinct_fin _) (.refl _) (achievable b pos) ok

theorem permitted (pos : Positive b) (scale : 0 < b.denominator)
    {p : List (CheckId b)} (order : p.Perm (list b)) :
    Quota.Appears (suite b) (list b) (allowance b) p ↔
      ∀ xs, xs ∈ cuts b → (p.take xs.length).Perm xs := by
  rw [allowance,TargetGroups.all_orders (suite b) (ws := list b) scale pos (Counting.distinct_fin _) order (achievable b pos)]
  simp [cuts,allowance,TargetGroups.Fixed]

end Delegation.CheckOrder
