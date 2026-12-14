import Delegation.Repetition

/-!
A passing release is a possible case. A check answers one deterministic
Boolean question, possibly costing a different amount of time from its
neighbors. Adaptive trees may repeat checks and request information
outside the suite. Each seed must detect any failure correctly.
-/
namespace Delegation.Detection
open Planner Completion Lottery Subset

abbrev Policy (X : Type) := Plan X Bool
variable {X : Type} {ws : List X} {p : Policy X} {w : X → Bool} {i : X}

def verdict (w : X → Bool) : Policy X → Bool
  | .stop b => b
  | .ask j l r => if w j then verdict w r else verdict w l

def spine : Policy X → List X
  | .stop _ => []
  | .ask j l _ => j :: spine l

def plan : List X → Policy X
  | [] => .stop false
  | j::js => .ask j (plan js) (.stop true)

def Correct (ws : List X) (p : Policy X) := ∀ w, verdict w p = ws.any w

theorem right (ws : List X) : Correct ws (plan ws) := by
  intro w
  induction ws with
  | nil => rfl
  | cons i is ih =>
    cases e : w i <;> simp [plan,verdict,e,ih]

variable [DecidableEq X]
def only (i : X) (j : X) := decide (j = i)

omit [DecidableEq X] in
theorem negative (p : Policy X) (w : X → Bool) (miss : ∀ i, i ∈ spine p → w i = false) :
    verdict w p = verdict (fun _ => false) p := by
  induction p with
  | stop _ => rfl
  | ask j l r il _ =>
    have first := miss j List.mem_cons_self
    simp [verdict,first,il (fun i h => miss i (List.mem_cons_of_mem _ h))]

theorem demands (valid : Correct ws p) : ws ⊆ spine p := by
  intro i hi
  by_cases mem : i ∈ spine p
  · exact mem
  · have same := negative p (only i) (by
      intro j hj
      have ne : j ≠ i := fun e => mem (e ▸ hj)
      simp [only,ne])
    have y : ws.any (only i) = true := List.any_eq_true.mpr ⟨i,hi,by simp [only]⟩
    rw [valid,valid,y] at same
    simp at same

variable (g : Suite X)

def elapsed (w : X → Bool) : Policy X → Nat
  | .stop _ => 0
  | .ask j l r => g.time j + if w j then elapsed w r else elapsed w l

omit [DecidableEq X] in
theorem all_clear (p : Policy X) :
    elapsed g (fun _ => false) p = duration g (spine p) := by
  induction p with
  | stop b => rfl
  | ask j l r il _ =>
    simp only [elapsed,Bool.false_eq_true,if_false,il]
    rfl

theorem necessary (p : Policy X) (i : X) :
    finish g i (spine p) ≤ elapsed g (only i) p := by
  induction p with
  | stop => exact Nat.le_refl _
  | ask j l r il _ =>
    rw [spine,finish,elapsed]
    by_cases eq : j = i
    · simp [only,eq]
    · simp [only,eq,il]

theorem faster (ws : List X) (hit : w i = true) :
    elapsed g w (plan ws) ≤ finish g i ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    by_cases eq : j = i
    · simp [finish,plan,elapsed,eq,hit]
    · cases h : w j <;> simp [finish,plan,elapsed,eq,h,ih]

omit [DecidableEq X] in
theorem within (ws : List X) (w : X → Bool) :
    elapsed g w (plan ws) ≤ duration g ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    have eq : duration g (j::js) = g.time j + duration g js := rfl
    cases h : w j <;> simp [plan,elapsed,h,eq,ih]

theorem hard_limit (clean : ws.Nodup) (ok : Correct ws p) :
    duration g ws ≤ elapsed g (fun _ => false) p := by
  rw [all_clear]
  exact suite_floor g clean (demands ok)

theorem last (clean : ws.Nodup) (has : ws ≠ []) (ok : Correct ws p) :
    ∃ i, i ∈ ws ∧ duration g ws ≤ elapsed g (only i) p := by
  obtain ⟨i,here,late⟩ := slow g has clean (demands ok)
  exact ⟨i,here,Nat.le_trans late (necessary _ _ _)⟩

end Delegation.Detection
