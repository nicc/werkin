import Delegation.Thin

/-!
A named repeated job description. Balances are indexed by resource.
An output row chooses one workflow for a public job type and the
controller moves to the indicated row after its observation.
-/
namespace Delegation.Capacity
open Energy Dickson

structure Result where
  next : String
  earn : List Nat
  spend : List Nat
  deriving Repr
structure Job where
  mode : String
  name : String
  no : Result
  yes : Result
  deriving Repr
structure Brief where
  title : String
  resources : List String
  modes : List String
  start : String
  initial : List Nat
  jobs : List Job
  deriving Repr

variable (w : Brief)
abbrev Mode := Fin w.modes.length
abbrev Q := Fin w.jobs.length
abbrev State := Position w.modes.length w.resources.length
abbrev Rows := Table w.modes.length w.resources.length (Q w)

def name (m : Mode w) := w.modes.get m
def balance (xs : List Nat) : Pareto.Cost w.resources.length := fun i => xs[i.val]?.getD 0

def out (m : Mode w) (q : Q w) (b : Bool) : Outcome w.modes.length w.resources.length :=
  let job := w.jobs.get q
  let o := if b then job.yes else job.no
  let dest := w.modes.idxOf o.next
  ⟨if h : dest < w.modes.length then ⟨dest,h⟩ else m,balance w o.earn,balance w o.spend⟩

def game : Work w.modes.length w.resources.length (Q w) :=
  ⟨fun m => (List.finRange _).filter (fun q => (w.jobs.get q).mode == name w m),out w⟩

def initial (s : Mode w) : State w := ⟨s,balance w w.initial⟩
def run (s : Mode w) := install (game w) (initial w s)
def firstRow (s : Mode w) (rows : Rows w) := locate rows (initial w s)
def jump (rows : Rows w) (i : Fin rows.length) (b : Bool) :=
  let z := rows.get i
  locate rows (step (game w) z.1 z.2 b)

theorem start_ok {s : Mode w} {rows : Rows w} (hit : run w s = .ok rows) :
    firstRow w s rows < rows.length :=
  locate_iff.mpr (installed (game w) hit).1

theorem jump_ok {s : Mode w} {rows : Rows w} (hit : run w s = .ok rows)
    (i : Fin rows.length) (b : Bool) : jump w rows i b < rows.length :=
  locate_iff.mpr ((((installed (game w) hit).2.1 _ (rows.get_mem i)).2 b).2)

def follow {s : Mode w} {rows : Rows w} (hit : run w s = .ok rows) :
    Machine (Fin rows.length) (Q w) where
  action i := (rows.get i).2
  next i b := ⟨jump w rows i b,jump_ok w hit i b⟩

theorem certified {s : Mode w} {rows : Rows w} (hit : run w s = .ok rows) :
    Keeps (game w) (follow w hit) ⟨firstRow w s rows,start_ok w hit⟩ (initial w s) :=
  keeps _ (installed (game w) hit).2.1 _ (located (installed (game w) hit).1)

theorem losing {s : Mode w} {n : Nat} (miss : run w s = .error n) :
    ¬Alive (game w) n (initial w s) :=
  refused (game w) miss

theorem exact (s : Mode w) :
    (∃ rows, run w s = .ok rows) ↔ ∀ n, Alive (game w) n (initial w s) := by
  constructor
  · rintro ⟨rows,hit⟩ n
    exact runs_alive _ (certified w hit n)
  · intro ok
    cases h : run w s with
    | error n => exact (losing w h (ok n)).elim
    | ok rows => exact ⟨rows,rfl⟩

end Delegation.Capacity
