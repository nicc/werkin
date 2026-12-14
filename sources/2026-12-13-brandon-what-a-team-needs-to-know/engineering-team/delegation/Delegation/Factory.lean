import Delegation.Rectangular
import Delegation.Casewise

/-!
Combine per-job adaptive synthesis, a proposed reporting channel and
a recurring balance controller. Each workflow must meet its own hard
deadline and acceptable-action relation before any accounting begins.
-/
namespace Delegation.Factory
open Planner Pareto Dickson

structure Work (d k : Nat) (W Q A S : Type) where
  task : Fin d → Acquire.Task W Q A
  cases : Fin d → List W
  deadline : Fin d → Nat
  meter : Fin d → Fin k → W → Q → Nat
  channels : Fin d → List S
  report : Fin d → S → W → Bool
  price : Fin d → S → Cost k
  allowance : Fin d → Cost k
  next : Fin d → Fin d

variable {d k : Nat} {W Q A S : Type} (t : Work d k W Q A S)
abbrev Policy (Q A S : Type) := S × Plan Q A

structure WellFormed : Prop where
  full : ∀ u, Acquire.Full (t.task u)
  unique : ∀ u, (t.cases u).Nodup
  nonempty : ∀ u, t.cases u ≠ []

/-- For a constant report use two copies of the only possible case set.
The same branch can be used consistently in the installed controller. -/
def branch (u : Fin d) (s : S) (b : Bool) :=
  let cell := (t.cases u).filter (fun w => t.report u s w == b)
  if cell.isEmpty then t.cases u else cell

theorem listed {u : Fin d} {s : S} {b : Bool} {w : W} (mem : w ∈ branch t u s b) :
    w ∈ t.cases u := by
  rw [branch] at mem
  split at mem
  · exact mem
  · exact (List.mem_filter.mp mem).1

theorem observed {u : Fin d} {w : W} (mem : w ∈ t.cases u) (s : S) :
    w ∈ branch t u s (t.report u s w) := by
  rw [branch]
  split
  · exact mem
  · exact List.mem_filter.mpr ⟨mem,by simp⟩

def system : Session.Brief d k (Policy Q A S) W where
  valid u z := z.1 ∈ t.channels u ∧
    Acquire.Works (t.task u) (t.cases u) (t.deadline u) z.2
  cases u z := branch t u z.1
  target u _ _ := t.next u
  earn u _ _ := t.allowance u
  spend u z w := fun i => t.price u z.1 i +
    Casewise.path (t.task u) (t.meter u) z.2 w i

theorem live (ok : WellFormed t) : Session.viable (system t) := by
  intro u z _ b
  change branch t u z.1 b ≠ []
  rw [branch]
  split
  · exact ok.nonempty _
  · rename_i h
    exact fun eq => h (by rw [eq]; rfl)

variable [DecidableEq W]

def options (u : Fin d) :=
  let plans := Casewise.menu (t.task u) (t.cases u) (t.meter u) (t.deadline u)
  (t.channels u).flatMap (fun s => plans.map (s,·))

theorem complete (ok : WellFormed t) : Session.Complete (system t) (options t) := by
  constructor
  · intro u z mem
    obtain ⟨s,allowed,sub⟩ := List.mem_flatMap.mp mem
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp sub
    exact ⟨allowed,Casewise.allowed (ok.full _) h⟩
  · rintro u ⟨s,p⟩ ⟨allowed,correct⟩
    obtain ⟨q,mem,le⟩ := Casewise.covers (ok.full u) (ok.unique u) (t.meter u) correct
    refine ⟨(s,q),List.mem_flatMap.mpr ⟨s,allowed,List.mem_map.mpr ⟨q,mem,rfl⟩⟩,?_⟩
    intro b
    refine ⟨rfl,?_⟩
    intro i
    apply Nat.add_le_add_right
    rw [Session.worst,Session.peak_iff]
    intro w hw
    have price : (system t).spend u (s,q) w i ≤ (system t).spend u (s,p) w i :=
      Nat.add_le_add_left (le w (listed t hw) i) _
    exact Nat.le_trans price
      ((Session.peak_iff (fun z => (system t).spend u (s,p) z i) _ _).mp
        (Nat.le_refl _) _ hw)

def game := Session.game (system t) (options t)
def plan := Energy.install (game t)

theorem synthesized (ok : WellFormed t) (x : Position d k) :
    (∃ rows, plan t x = .ok rows) ↔
      ∃ M : Type, ∃ a : Energy.Machine M (Policy Q A S), ∃ m,
        Session.Lasts (system t) a m x :=
  Session.synthesized _ (live t ok) (complete t ok) x

theorem impossible (ok : WellFormed t) {x : Position d k} {n : Nat}
    (miss : plan t x = .error n) {M : Type}
    (a : Energy.Machine M (Policy Q A S)) (m : M) :
    ¬ Session.Handles (system t) a n m x :=
  Session.unavoidable _ (live t ok) (complete t ok) miss

end Delegation.Factory
