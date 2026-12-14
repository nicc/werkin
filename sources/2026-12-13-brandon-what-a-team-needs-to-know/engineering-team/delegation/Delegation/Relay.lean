import Delegation.Factory
import Delegation.Crew

/-!
Recurring private-information teams with selectable post-job reports.
An observer is a trusted source of a scenario label. Only a synthesized
one-bit function of the label persists at the next job. Costs of sending
a bit and acquiring the label are charged to separate named accounts.
-/
namespace Delegation.Relay
open Distributed Dickson

structure Observer where
  name : String
  observations : List String
  price : List Nat
  deriving Repr
structure Shift where
  name : String
  cases : List String
  next : String
  allowance : List Nat
  channels : List Observer
  deriving Repr
structure Brief where
  team : Crew.Brief
  resources : List String
  initial : List Nat
  perMessage : List (List Nat)
  start : String
  shifts : List Shift
  deriving Repr

abbrev Code := Observer × (String → Bool)

def labels : List String → List String
  | [] => []
  | k::ks => if k ∈ ks then labels ks else k::labels ks

theorem lists (k : String) (ks : List String) : k ∈ labels ks ↔ k ∈ ks := by
  induction ks with
  | nil => simp [labels]
  | cons x xs ih =>
    rw [labels]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun d => d.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [ih]

def channels (os : List Observer) : List Code :=
  os.flatMap fun o => (Tables.enum [false,true] false (labels o.observations)).map (o,·)

theorem encode {os : List Observer} {o : Observer} (mem : o ∈ os) (f : String → Bool) :
    ∃ g, (o,g) ∈ channels os ∧ ∀ x, x ∈ o.observations → g x = f x := by
  obtain ⟨g,h,ok⟩ := Tables.on_keys (ys := [false,true]) false (labels o.observations) f
    (fun x _ => by cases f x <;> simp)
  exact ⟨g,List.mem_flatMap.mpr ⟨o,mem,List.mem_map.mpr ⟨g,h,rfl⟩⟩,
    fun x hx => ok x ((lists x _).mpr hx)⟩

theorem only_observers {os : List Observer} {s : Code} (h : s ∈ channels os) : s.1 ∈ os := by
  obtain ⟨o,mem,sub⟩ := List.mem_flatMap.mp h
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp sub
  exact mem

variable (w : Brief)
abbrev Mode := Fin w.shifts.length
abbrev Case := Fin w.team.scenarios.length
abbrev Probe := Send (Crew.Actor w.team) (Crew.Signal w.team)
abbrev Reply := Directive (Crew.Actor w.team) (Crew.Signal w.team) (Crew.Act w.team)
abbrev Protocol := Factory.Policy (Probe w) (Reply w) Code
abbrev Rows := Energy.Table w.shifts.length w.resources.length (Protocol w)
abbrev State := Position w.shifts.length w.resources.length

def work : Work (Case w) (Crew.Actor w.team) (Crew.Signal w.team) (Crew.Act w.team) where
  view i x := (Crew.task w.team).view i (w.team.scenarios.get x)
  joint x := (Crew.task w.team).joint (w.team.scenarios.get x)
  extra := (Crew.task w.team).extra

def worlds (u : Mode w) : List (Case w) :=
  (List.finRange _).filter fun x => (w.shifts.get u).cases.contains (w.team.scenarios.get x).name

def bill (xs : List Nat) : Pareto.Cost w.resources.length := fun i => xs[i.val]?.getD 0
def signal (s : Code) (x : Case w) := s.2 (s.1.observations[x.val]?.getD "")

def spec : Factory.Work w.shifts.length w.resources.length (Case w) (Probe w) (Reply w) Code where
  task _ := compile (work w) (Crew.catalog w.team)
  cases := worlds w
  deadline _ := w.team.deadline
  meter _ i _ q := bill w (w.perMessage[q.1.val]?.getD []) i
  channels u := channels (w.shifts.get u).channels
  report _ := signal w
  price _ s := bill w s.1.price
  allowance u := bill w (w.shifts.get u).allowance
  next u :=
    let j := (w.shifts.map Shift.name).idxOf (w.shifts.get u).next
    if h : j < w.shifts.length then ⟨j,h⟩ else u

theorem valid (has : ∀ u, worlds w u ≠ []) : Factory.WellFormed (spec w) :=
  ⟨fun _ => full _ _ (Crew.complete w.team),
    fun _ => List.Pairwise.filter _ (Counting.distinct_fin _),has⟩

theorem job {u : Mode w} {p : Protocol w} (ok : (Factory.system (spec w)).valid u p) :
    p.1.1 ∈ (w.shifts.get u).channels ∧ Delivers (work w) (worlds w u) w.team.deadline p.2 :=
  ⟨only_observers ok.1,(reduction _ _ _ _ _).mp ok.2⟩

def initial (u : Mode w) : State w := ⟨u,bill w w.initial⟩

/-- Materialize the per-shift frontiers once. -/
def saved {d : Nat} {A : Type} (f : Fin d → List A) : Fin d → List A :=
  let cache := List.ofFn f
  fun i => cache[i.val]?.getD []

theorem saved_eq {d : Nat} {A : Type} (f : Fin d → List A) : saved f = f := by
  funext i
  have h : i.val < (List.ofFn f).length := by simp
  simp [saved,List.getElem?_eq_getElem h]

def run (u : Mode w) :=
  Energy.install (Session.game (Factory.system (spec w)) (saved (Factory.options (spec w))))
    (initial w u)

theorem equivalent (u : Mode w) : run w u = Factory.plan (spec w) (initial w u) := by
  rw [run,saved_eq]; rfl

def jump (rows : Rows w) (i : Fin rows.length) (b : Bool) :=
  let z := rows.get i
  Energy.locate rows (Energy.step (Factory.game (spec w)) z.1 z.2 b)

theorem exact (has : ∀ u, worlds w u ≠ []) (u : Mode w) :
    (∃ rows, run w u = .ok rows) ↔
      ∃ M : Type, ∃ a : Energy.Machine M (Protocol w), ∃ m,
        Session.Lasts (Factory.system (spec w)) a m (initial w u) := by
  rw [equivalent]
  exact Factory.synthesized _ (valid w has) _

theorem successful (has : ∀ u, worlds w u ≠ []) {u : Mode w} {rows : Rows w}
    (hit : run w u = .ok rows) :
    ∃ a : Energy.Machine (Fin rows.length) (Protocol w), ∃ m,
      m.val = Energy.locate rows (initial w u) ∧
      (∀ i, a.action i = (rows.get i).2) ∧
      (∀ i b, (a.next i b).val = jump w rows i b) ∧
      Session.Lasts (Factory.system (spec w)) a m (initial w u) := by
  rw [equivalent] at hit
  obtain ⟨start,closed,_⟩ := Energy.installed (Factory.game (spec w)) hit
  exact ⟨Energy.machine _ closed, Energy.index _ _ start,rfl,fun _ => rfl,fun _ _ => rfl,
    fun n => Session.follows _ (Factory.complete _ (valid w has))
      (Energy.below_refl _) (Energy.keeps _ closed _ (Energy.located start) n)⟩

theorem impossible (has : ∀ u, worlds w u ≠ []) {u : Mode w} {n : Nat}
    (miss : run w u = .error n) {M : Type} (a : Energy.Machine M (Protocol w)) (m : M) :
    ¬ Session.Handles (Factory.system (spec w)) a n m (initial w u) := by
  rw [equivalent] at miss
  exact Factory.impossible _ (valid w has) miss a m

end Delegation.Relay
