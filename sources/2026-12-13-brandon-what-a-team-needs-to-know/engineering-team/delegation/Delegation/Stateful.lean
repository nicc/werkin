import Delegation.Strategy
import Delegation.Counting

/-! A finite graph brief. On an edge the team sees one Boolean
acknowledgment and updates its set of possibilities. The true state,
including hidden changes, need never be announced. -/
namespace Delegation.Stateful
open Experiment Attractor Planner

structure Move where
  name : String
  actor : String
  time : Nat
  deriving Repr

structure Edge where
  move : String
  no : List String
  yes : List String
  deriving Repr

structure State where
  name : String
  allow : List String
  edges : List Edge
  deriving Repr

structure Work where
  title : String
  states : List State
  initial : List String
  moves : List Move
  actions : List String
  deadline : Nat
  includeController : Bool
  deriving Repr

variable (w : Work)

abbrev S := Fin w.states.length
abbrev Q := Fin w.moves.length
abbrev A := Fin w.actions.length
abbrev Book := Plan (Q w) (A w)

def worlds : List (S w) := List.finRange _
def subsetNamed (names : List String) : List (S w) :=
  (worlds w).filter fun u => names.contains (w.states.get u).name
def start := subsetNamed w w.initial

def next (q : Q w) (s : S w) (b : Bool) :=
  match (w.states.get s).edges.find? (fun e => e.move == (w.moves.get q).name) with
  | none => []
  | some e => subsetNamed w (if b then e.yes else e.no)

def task : Task (S w) (Q w) (A w) where
  actions := List.finRange _
  moves := List.finRange _
  ok s a := (w.states.get s).allow.contains (w.actions.get a)
  after := next w
  extra q := (w.moves.get q).time - 1

theorem complete : Full (task w) := ⟨Counting.all_fin,Counting.all_fin⟩

def best := quickest (task w) (worlds w) (start w)
def safe := survival (task w) (worlds w)
def control := choose (game (task w)) (safe w)

theorem certified {v : Nat} {p : Book w} (hit : best w = some (v,p)) :
    Sure (task w) (start w) v p ∧
    ∀ d, Possible (task w) (start w) d → v ≤ d := by
  obtain ⟨sure,_,low⟩ := quickest_optimal (task w) (complete w) Counting.all_fin hit
  exact ⟨sure,low⟩

theorem meets_deadline {v : Nat} {p : Book w} (hit : best w = some (v,p)) :
    Possible (task w) (start w) w.deadline ↔ v ≤ w.deadline := by
  obtain ⟨sure,low⟩ := certified w hit
  exact ⟨low _,fun le => later _ (complete w) le ⟨p,sure⟩⟩

theorem impossible :
    best w = none ↔ ∀ d, ¬ Possible (task w) (start w) d :=
  quickest_none _ (complete w) Counting.all_fin _

theorem safety (acts : 0 < w.actions.length) (ws : List (S w)) :
    safe w ws = true ↔ ∃ p, Always (task w) ws p := by
  letI : Nonempty (A w) := ⟨⟨0,acts⟩⟩
  exact survival_exact _ (complete w) Counting.all_fin _

theorem controls (acts : 0 < w.actions.length) (ws : List (S w)) (admitted : safe w ws = true) :
    Always (task w) ws (operate (game (task w)) (control w) ws) := by
  letI : Nonempty (A w) := ⟨⟨0,acts⟩⟩
  obtain ⟨p,ok⟩ := (safety w acts ws).mp admitted
  unfold control safe
  rw [survival_eq (task w) (worlds := worlds w) Counting.all_fin]
  exact (history_cutoff _ (complete w) Counting.all_fin ws).mp ⟨p,ok _⟩

end Delegation.Stateful
