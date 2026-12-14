import Delegation.Paths

/-! A tight separation between minimum worst-case charge and minimum
human intervention. The task is a fresh case with no cached preference. -/
namespace Delegation.Review
open Planner Acquire

inductive Status where
  | lost | partialSave | playable
  deriving DecidableEq, Repr

inductive Probe where
  | metadata | audio | human
  deriving DecidableEq, Repr

open Status Probe
-- true means a durable record alone suffices for this user and task.
abbrev World := Status × Bool

def worlds : List World :=
  [(lost,false),(lost,true),(partialSave,false),(partialSave,true),
   (playable,false),(playable,true)]

def read : Probe → World → Bool
  | metadata, w => w.1 != lost
  | audio, w => w.1 == playable
  | human, w => w.2

def desired (w : World) : Bool :=
  if w.2 then read metadata w else read audio w

-- h extra units for consulting a person. All probes cost at least one.
def task (h : Nat) : Task World Probe Bool where
  actions := [false,true]
  probes := [metadata,audio,human]
  ok w a := a == desired w
  read := read
  extra := fun | human => h | _ => 0

abbrev Workflow := Plan Probe Bool
def Correct (h : Nat) (p : Workflow) : Prop :=
  ∀ w, action (task h) w p = desired w

theorem all_worlds (w : World) : w ∈ worlds := by
  rcases w with ⟨s,b⟩
  cases s <;> cases b <;> simp [worlds]

theorem full (h : Nat) : Full (task h) := by
  constructor
  · intro a; cases a <;> simp [task]
  · intro q; cases q <;> simp [task]

theorem works_iff (h b : Nat) (p : Workflow) :
    Works (task h) worlds b p ↔ Correct h p ∧ ∀ w, price (task h) w p ≤ b := by
  constructor
  · intro valid
    exact ⟨fun w => beq_iff_eq.mp (valid w (all_worlds w)).1, fun w => (valid w (all_worlds w)).2⟩
  · rintro ⟨ok,lt⟩ w _
    exact ⟨beq_iff_eq.mpr (ok w), lt w⟩

def fastest : Workflow :=
  .ask human (.ask audio (.stop false) (.stop true)) (.ask metadata (.stop false) (.stop true))

def selective : Workflow :=
  .ask metadata (.stop false)
    (.ask audio (.ask human (.stop false) (.stop true)) (.stop true))

theorem fastest_works (h : Nat) : Works (task h) worlds (h+2) fastest := by
  rw [works_iff]
  constructor <;> rintro ⟨s,p⟩ <;> cases s <;> cases p <;>
    simp [fastest,task,read,desired,action,price,fee]

theorem selective_works (h : Nat) : Works (task h) worlds (h+3) selective := by
  rw [works_iff]
  constructor <;> rintro ⟨s,p⟩ <;> cases s <;> cases p <;>
    simp [selective,task,read,desired,action,price,fee] <;> omega

theorem selective_exact (h : Nat) (w : World) :
    human ∈ trace (task h) w selective ↔ w.1 = partialSave := by
  rcases w with ⟨s,p⟩
  cases s <;> simp [selective,task,read,trace]

variable {h : Nat} {p : Workflow}

/-- The two policies must be distinguished in every partial recovery. -/
theorem partial_needs_human (ok : Correct h p) (pref : Bool) :
    human ∈ trace (task h) (partialSave,pref) p := by
  apply must_read (task h) (y := (partialSave,!pref))
  · rw [ok,ok]
    cases pref <;> decide
  · intro q ne
    cases q <;> simp_all [task,read] <;> decide

theorem strict_needs_audio (ok : Correct h p) :
    audio ∈ trace (task h) (partialSave,false) p := by
  apply must_read (task h) (y := (playable,false))
  · rw [ok,ok]; decide
  · intro q ne
    cases q <;> simp_all [task,read] <;> decide

theorem lenient_needs_metadata (ok : Correct h p) :
    metadata ∈ trace (task h) (partialSave,true) p := by
  apply must_read (task h) (y := (lost,true))
  · rw [ok,ok]; decide
  · intro q ne
    cases q <;> simp_all [task,read] <;> decide

theorem worst_lower {b : Nat} (works : Works (task h) worlds b p) : h+2 ≤ b := by
  obtain ⟨ok,bound⟩ := (works_iff _ _ _).mp works
  exact Nat.le_trans (price_two (task h) (by decide : human ≠ audio)
    (partial_needs_human ok false) (strict_needs_audio ok)) (bound _)

/-- Every minimax-optimal workflow must interrupt a person first,
even if that interruption is arbitrarily costly. -/
theorem fastest_must_ask_first (works : Works (task h) worlds (h+2) p) :
    ∃ l r, p = .ask human l r := by
  obtain ⟨ok,bound⟩ := (works_iff _ _ _).mp works
  cases p with
  | stop a => have bad := partial_needs_human ok true; simp [trace] at bad
  | ask q l r =>
    cases q with
    | human => exact ⟨l,r,rfl⟩
    | metadata =>
      have bad := Nat.le_trans (price_extra (task h) (by decide : human ≠ audio)
        (by decide : human ≠ metadata) (by decide : audio ≠ metadata)
        (partial_needs_human ok false) (strict_needs_audio ok)) (bound _)
      simp [fee,task] at bad; omega
    | audio =>
      have bad := Nat.le_trans (price_extra (task h) (by decide : human ≠ metadata)
        (by decide : human ≠ audio) (by decide : metadata ≠ audio)
        (partial_needs_human ok true) (lenient_needs_metadata ok)) (bound _)
      simp [fee,task] at bad; omega

/-- Even skipping one interruption costs at least one extra worst-case
unit. The selective plan achieves this and skips every skippable interruption. -/
theorem sparing_lower {b : Nat} (works : Works (task h) worlds b p) {w : World}
    (quiet : human ∉ trace (task h) w p) : h+3 ≤ b := by
  apply Classical.byContradiction
  intro lt
  have bounded : Works (task h) worlds (h+2) p := by
    intro v hv
    obtain ⟨eq,c⟩ := works v hv
    exact ⟨eq,by omega⟩
  obtain ⟨l,r,rfl⟩ := fastest_must_ask_first bounded
  exact quiet (by simp [trace])

-- A tiny instance checks the actual executable, in kernel reduction.
theorem planner_example : synth (task 4) worlds 6 = some (6,fastest) := by decide

end Delegation.Review
