import Delegation.Linear

/-!
A one-decision engineering problem realizes the sharp price example.
Every interface can read the same bit correctly. A specialist spends
one resource, a shared implementation draws evenly on all resources.
The task is fixed before the team chooses a protocol or any prices.
-/
namespace Delegation.Exchange
open Planner Acquire Pareto Linear

abbrev Channel (k : Nat) := Option (Fin k)
abbrev Workflow (k : Nat) := Plan (Channel k) Bool

def task (k : Nat) : Task Bool (Channel k) Bool where
  actions := [false,true]
  probes := none :: (List.finRange k).map some
  ok w a := w == a
  read _ w := w
  extra _ := 0

def feasible {k : Nat} := Works (task k) [false,true] 1

def one {k : Nat} (q : Channel k) : Workflow k := .ask q (.stop false) (.stop true)

def usage {k : Nat} (c s : Nat) : Channel k → Cost k
  | none => spread k c
  | some i => focus s i

def use {k : Nat} (c s : Nat) (p : Workflow k) : Cost k :=
  fun i => Load.path (task k) (fun _ q => usage c s q i) false p

variable {k c s : Nat} {p : Workflow k}

theorem one_ok (q : Channel k) : feasible (one q) := by
  intro w _
  cases w <;> exact ⟨rfl,Nat.le_refl _⟩

theorem used (c s : Nat) (q : Channel k) : use c s (one q) = usage c s q := rfl

theorem forced (ok : feasible p) : ∃ q, p = one q := by
  obtain ⟨a,x⟩ := ok false (by simp)
  obtain ⟨b,y⟩ := ok true (by simp)
  cases p with
  | stop v => cases v <;> contradiction
  | ask q l r =>
    simp only [action,price,fee,task,Bool.false_eq_true,if_false,if_true] at a b x y
    cases l with
    | ask _ _ _ => simp [price,fee,task] at x; omega
    | stop u =>
      cases r with
      | ask _ _ _ => simp [price,fee,task] at y; omega
      | stop v =>
        cases u <;> cases v <;> first | contradiction | exact ⟨q,rfl⟩

theorem unique_fit (large : c < s) (ok : feasible p) :
    Le (use c s p) (spread k c) ↔ p = one none := by
  constructor
  · intro cap
    obtain ⟨_|i,rfl⟩ := forced ok
    · rfl
    · have bad : s ≤ c := by simpa [used,usage,focus,spread] using cap i
      omega
  · rintro rfl
    exact reflexive _

def Cheapest (c s : Nat) (prices : Cost k) (p : Workflow k) :=
  feasible p ∧ ∀ q, feasible q → bill prices (use c s p) ≤ bill prices (use c s q)

theorem attained (c s : Nat) (prices : Cost k) :
    ∃ p : Workflow k, Cheapest c s prices p := by
  let options := (task k).probes.map (fun q => (bill prices (usage c s q),one q))
  have has : (bill prices (usage c s none),one (k := k) none) ∈ options :=
    List.mem_map.mpr ⟨none,List.mem_cons_self,rfl⟩
  obtain ⟨z,hit,_⟩ := Score.best_le has
  obtain ⟨mem,win⟩ := Score.best_spec hit
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨one a,one_ok _,?_⟩
  intro p ok
  obtain ⟨q,rfl⟩ := forced ok
  have possible : q ∈ (task k).probes := by
    cases q with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,Counting.all_fin i,rfl⟩)
  exact win _ (List.mem_map.mpr ⟨q,possible,rfl⟩)

/-- Every nontrivial nonnegative price vector selects a design with
an overloaded resource. Even tie breaking cannot rescue this case. -/
theorem unsupported (small : s < k*c) {prices : Cost k} (positive : 0 < mass prices)
    (best : Cheapest c s prices p) :
    ∃ i, p = one (some i) ∧ use c s p i = s := by
  obtain ⟨_|i,rfl⟩ := forced best.1
  · obtain ⟨j,beat⟩ := cheaper prices positive small
    exact (Nat.not_lt_of_le (best.2 _ (one_ok (some j))) beat).elim
  · exact ⟨i,rfl,by simp [used,usage,focus]⟩

theorem sharp (many : 2 ≤ k) (enough : 2 ≤ c) (prices : Cost k) (positive : 0 < mass prices) :
    (feasible (one (k := k) none) ∧ Le (use c (k*c-1) (one none)) (spread k c)) ∧
    (∀ p : Workflow k, Cheapest c (k*c-1) prices p →
      ∃ i, c < use c (k*c-1) p i ∧ use c (k*c-1) p i + 1 = k*c) ∧
    (∀ i : Fin k, Load.total (List.finRange k) (fun j => use c (k*c-1) (one (some j)) i) < k*c) := by
  have large := Nat.mul_le_mul_right c many
  have small : k*c-1 < k*c := by omega
  refine ⟨⟨one_ok _,reflexive _⟩,?_,?_⟩
  · intro p best
    obtain ⟨i,_,eq⟩ := unsupported small positive best
    exact ⟨i,by omega,by omega⟩
  · intro i
    change Load.total (List.finRange k) (fun j => focus (k*c-1) j i) < k*c
    rw [mixture]; exact small

end Delegation.Exchange
