import Delegation.Core

/-! A hypothetical contract. Acknowledgment is required as soon as the
promised evidence exists. This is not an assertion about a shipping app. -/
namespace Delegation.ProjectR

-- The mark record is already durable. The audio may finish later.
inductive Stage where
  | initial | stillWaiting | playable
  deriving DecidableEq

def age : Stage → Nat
  | .initial => 0
  | _ => 1

def audioReady : Stage → Bool
  | .playable => true
  | _ => false

-- true = the promise requires playable audio, false = metadata suffices.
abbrev Event := Bool × Stage

def confirm (e : Event) : Bool := !e.1 || audioReady e.2

-- A worker sees a clock and an unchanged mark count. Only the clock varies.
def stale : Team Event Unit Bool Nat :=
  ⟨fun _ => (), Prod.fst, fun e => age e.2, fun e => age e.2⟩

def live : Team Event Unit Bool (Nat × Bool) :=
  ⟨fun _ => (), Prod.fst, fun e => (age e.2, audioReady e.2), fun e => age e.2⟩

theorem at_checkin : Exact stale 0 id confirm := by
  refine ⟨fun _ strict _ => !strict, ?_⟩
  rintro ⟨p, s⟩ he
  cases s <;> simp [stale, age, confirm, audioReady] at *

theorem no_initial_briefing (d : Nat) (h : 1 ≤ d) :
    ∀ (M : Type) (msg : Bool → M), ¬ Exact stale d msg confirm := by
  apply (impossible_iff_fork stale d confirm).mpr
  refine ⟨(true, .stillWaiting), (true, .playable), ?_, rfl⟩
  exact ⟨h, h, rfl, rfl, by decide⟩

theorem live_signal_suffices : Exact live 1 id confirm := by
  exact ⟨fun _ strict obs => !strict || obs.2, fun _ _ => rfl⟩

theorem policy_still_needed {M : Type} (msg : Bool → M)
    (works : Exact live 1 msg confirm) : msg true ≠ msg false := by
  exact (exact_iff_separates live 1 msg confirm).mp works
    (true, .initial) (false, .initial) ⟨by decide, by decide, rfl, rfl, by decide⟩

-- If the only rule were "never confirm too early", silence would meet it.
theorem silence_meets_safety :
    Can stale 1 (fun _ => ()) (fun e (a : Bool) => a = true → confirm e = true) := by
  exact ⟨fun _ _ _ => false, fun _ _ h => by contradiction⟩

end Delegation.ProjectR
