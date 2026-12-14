import Delegation.Runbook

/-!
Restarting exposes a useful signal and can destroy the only fast way to
answer the actual question. Acquiring a snapshot is initially silent.
-/
namespace Delegation.Capture
open Planner Experiment

inductive Phase where
  | raw | saved | erased
  deriving DecidableEq, Repr
inductive Move where
  | copy | replay | restart | archive
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  boot : Bool
  intact : Bool
  deriving DecidableEq, Repr

def emit (x : Bool) (w : State) (b : Bool) := if x = b then [w] else []

/-- Optional off-site retrieval takes k+1 time units. -/
def incident (slow : Option Nat) : Task State Move Bool where
  actions := [false,true]
  moves := [.restart,.copy,.replay,.archive]
  ok w a := w.intact == a
  after q w b :=
    match q with
    | .copy => if w.phase = .raw then emit false { w with phase := .saved } b else []
    | .replay => if w.phase = .saved then emit w.intact w b else []
    | .restart => emit w.boot { w with phase := .erased } b
    | .archive => if w.phase = .erased && slow.isSome then emit w.intact w b else []
  extra q := if q = .archive then slow.getD 0 else 0

def start : List State :=
  [⟨.raw,false,false⟩,⟨.raw,true,false⟩,⟨.raw,true,true⟩]

def saved : List State :=
  [⟨.saved,false,false⟩,⟨.saved,true,false⟩,⟨.saved,true,true⟩]

def lost : List State := [⟨.erased,true,false⟩,⟨.erased,true,true⟩]
def classified := Plan.ask (A := Bool) Move.replay (.stop false) (.stop true)
def secure := Plan.ask Move.copy classified (.stop false)

variable (slow : Option Nat)

theorem complete : Full (incident slow) := by
  constructor
  · intro a; cases a <;> simp [incident]
  · intro q; cases q <;> simp [incident]

theorem two : Sure (incident slow) start 2 secure := by
  intro w hw
  simp only [start,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> simp [secure,classified,Meets,live,fee,incident,emit]

theorem available (q : Move) :
    (∀ x, x ∈ start → live (incident slow) q x = true) ↔ q = .copy ∨ q = .restart := by
  cases q <;> simp [start,incident,emit,live]

theorem signals :
    update (incident slow) start .copy false = saved ∧
    update (incident slow) start .copy true = [] ∧
    update (incident slow) start .restart false = [⟨.erased,false,false⟩] ∧
    update (incident slow) start .restart true = lost := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem waits {ws : List State} (different : ∀ a, ¬ Sure (incident slow) ws 0 (.stop a))
    (nonempty : ws ≠ []) : ¬ Possible (incident slow) ws 0 := by
  rintro ⟨p,h⟩
  cases p with
  | stop a => exact different a h
  | ask q l r =>
    have := ((residual _ nonempty).mp h).2.1
    rw [fee] at this
    omega

theorem at_least_two {d : Nat} (ok : Possible (incident slow) start d) : 2 ≤ d := by
  obtain ⟨p,works⟩ := ok
  cases p with
  | stop a => cases a <;> simp [Sure,start,Meets,incident] at works
  | ask q l r =>
    obtain ⟨legal,paid,left,right⟩ := (residual _ (show start ≠ [] by decide)).mp works
    rcases (available slow q).mp legal with rfl|rfl
    · rw [(signals slow).1] at left
      have no := waits slow (ws := saved)
        (by intro a; cases a <;> simp [Sure,saved,Meets,incident]) (by decide)
      have pos : d - fee (incident slow) .copy ≠ 0 := by
        intro same
        rw [same] at left
        exact no ⟨_,left⟩
      rw [fee] at pos
      omega
    · rw [(signals slow).2.2.2] at right
      have no := waits slow (ws := lost)
        (by intro a; cases a <;> simp [Sure,lost,Meets,incident]) (by decide)
      have pos : d - fee (incident slow) .restart ≠ 0 := by
        intro same
        rw [same] at right
        exact no ⟨_,right⟩
      rw [fee] at pos
      omega

/-- Whatever follows restart, the remaining two worlds can be told
apart only via archive. Repeated restarts preserve this obstruction. -/
theorem rescue {p : Plan Move Bool} {d : Nat} (ok : Sure (incident slow) lost d p) :
    ∃ k, slow = some k ∧ k+1 ≤ d := by
  induction p generalizing d with
  | stop a => cases a <;> simp [Sure,lost,Meets,incident] at ok
  | ask q l r il ir =>
    obtain ⟨legal,paid,_,right⟩ := (residual _ (show lost ≠ [] by decide)).mp ok
    cases q with
    | copy | replay => simp [lost,live,incident] at legal
    | restart =>
      have again : update (incident slow) lost .restart true = lost := rfl
      rw [again] at right
      obtain ⟨k,eq,lower⟩ := ir right
      exact ⟨k,eq,by omega⟩
    | archive =>
      cases slow with
      | none => have h := legal _ List.mem_cons_self; contradiction
      | some k => exact ⟨k,rfl,paid⟩

def Splits (q : Move) :=
  update (incident slow) start q false ≠ [] ∧ update (incident slow) start q true ≠ []

theorem informative_penalty {q : Move} {l r : Plan Move Bool} {d : Nat}
    (splits : Splits slow q)
    (works : Sure (incident slow) start d (.ask q l r)) :
    q = .restart ∧ ∃ k, slow = some k ∧ k+2 ≤ d := by
  obtain ⟨legal,paid,_,right⟩ := (residual _ (show start ≠ [] by decide)).mp works
  rcases (available slow q).mp legal with rfl|rfl
  · exact (splits.2 (signals slow).2.1).elim
  · rw [(signals slow).2.2.2] at right
    obtain ⟨k,eq,lower⟩ := rescue slow right
    exact ⟨rfl,k,eq,by rw [fee] at paid lower; omega⟩

theorem informative_achievable (k : Nat) :
    Splits (some k) .restart ∧
    Sure (incident (some k)) start (k+2)
      (.ask .restart (.stop false) (.ask .archive (.stop false) (.stop true))) := by
  refine ⟨⟨by rw [(signals _).2.2.1]; simp,by rw [(signals _).2.2.2]; decide⟩,?_⟩
  intro w hw
  simp only [start,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> simp [Meets,live,fee,incident,emit]

theorem compiled :
    solve (incident none) start 2 = some (2,secure) ∧
      solve (incident (some 98)) start 2 = some (2,secure) := by decide

end Delegation.Capture
