import Delegation.Context

/-!
An illustrative recovery contract. Testing ends at the first playback
attempt. Both success and failure are absorbing states by design.
-/
namespace Delegation.Handoff
open Context Memory

def brief : Work :=
  ⟨"What must survive an agent handoff?",
    [⟨"durable A","Marked",["listening","durable A"]⟩,
     ⟨"durable B","Marked",["listening","durable B"]⟩,
     ⟨"cache only","Marked",["listening","mark without audio"]⟩,
     ⟨"mark without audio","Marked",["failed","mark without audio"]⟩,
     ⟨"listening","Playing",["listening","listening"]⟩,
     ⟨"failed","Unavailable",["failed","failed"]⟩],
    ["play","relaunch"]⟩

def durable : S brief := ⟨0,by decide⟩
def alternative : S brief := ⟨1,by decide⟩
def ephemeral : S brief := ⟨2,by decide⟩
def relaunch : E brief := ⟨1,by decide⟩
def play : E brief := ⟨0,by decide⟩

set_option maxHeartbeats 5000000 in
theorem run :
    actual brief = 5 ∧ write brief durable = write brief alternative ∧
    test brief durable ephemeral = some [relaunch,play] := by decide

theorem exact_size (m : Nat) : Size (machine brief) m ↔ 5 ≤ m := by
  rw [minimum brief durable,run.1]

theorem paths : Equivalent (machine brief) durable alternative :=
  (safe_merge brief _ _).mp run.2.1

theorem must_relaunch :
    response (machine brief) durable [relaunch,play] = "Playing" ∧
    response (machine brief) ephemeral [relaunch,play] = "Unavailable" ∧
    ∀ events, events.length < 2 →
      response (machine brief) durable events = response (machine brief) ephemeral events := by
  refine ⟨by decide,by decide,?_⟩
  intro events short
  apply Classical.byContradiction
  intro different
  exact Nat.not_le.mpr short ((exposes brief run.2.2).2 events different)

theorem human_screen_insufficient :
    ¬ Realizable (machine brief) (machine brief).report := by
  rintro ⟨p,ok⟩
  have same := minimal _ ok (x := durable) (y := ephemeral) (by decide)
  exact (exposes brief run.2.2).1 (congrFun same _)

end Delegation.Handoff
