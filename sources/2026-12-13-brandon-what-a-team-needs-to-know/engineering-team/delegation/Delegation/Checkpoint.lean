import Delegation.Isolate

/-!
Disjoint composition with a real invalidation boundary. A command
on one side preserves each possible hidden world on the other.
-/
namespace Delegation.Isolate
open Experiment Planner
variable (a b : Process)

def join : Process where
  World := a.World ⊕ b.World
  Command := a.Command ⊕ b.Command
  Config := a.Config × b.Config
  menu := a.menu.map Sum.inl ++ b.menu.map Sum.inr
  allow
    | .inl q, .inl w => a.allow q w
    | .inr q, .inr w => b.allow q w
    | _, _ => true
  effect
    | .inl q, .inl w => .inl (a.effect q w)
    | .inr q, .inr w => .inr (b.effect q w)
    | _, w => w
  done := Sum.elim a.done b.done
  cases x := (a.cases x.1).map Sum.inl ++ (b.cases x.2).map Sum.inr
  start := (a.start,b.start)
  tick x
    | .inl q => (a.tick x.1 q,x.2)
    | .inr q => (x.1,b.tick x.2 q)
  rank x := a.rank x.1 + b.rank x.2

theorem left (x : a.Config) (y : b.Config) (q : a.Command) :
    Ready (join a b) (x,y) (.inl q) ↔ Ready a x q := by
  simp [Ready,join,Sum.forall]

theorem right (x : a.Config) (y : b.Config) (q : b.Command) :
    Ready (join a b) (x,y) (.inr q) ↔ Ready b y q := by
  simp [Ready,join,Sum.forall]

theorem done (x : a.Config) (y : b.Config) :
    Done (join a b) (x,y) ↔ Done a x ∧ Done b y := by
  simp [Done,join,Sum.forall]

theorem join_ranked (ha : Ranked a) (hb : Ranked b) : Ranked (join a b) := by
  constructor
  · intro q
    cases q with
    | inl q => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q,ha.commands q,rfl⟩))
    | inr q => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q,hb.commands q,rfl⟩))
  · rintro ⟨x,y⟩
    rw [done,ha.cleared,hb.cleared]
    exact Nat.add_eq_zero_iff.symm
  · rintro ⟨x,y⟩ q
    cases q with
    | inl q => simp [join,← ha.corresponds,List.map_map,Function.comp_def]
    | inr q => simp [join,← hb.corresponds,List.map_map,Function.comp_def]
  · rintro ⟨x,y⟩ q h
    cases q with
    | inl q =>
      have sub := ha.decrease x q ((left _ _ _ _ _).mp h)
      change a.rank (a.tick x q) + b.rank y + 1 = a.rank x + b.rank y
      omega
    | inr q =>
      have sub := hb.decrease y q ((right _ _ _ _ _).mp h)
      change a.rank x + b.rank (b.tick y q) + 1 = a.rank x + b.rank y
      omega
  · rintro ⟨x,y⟩ h
    change 0 < a.rank x + b.rank y at h
    by_cases pos : 0 < a.rank x
    · obtain ⟨q,hq⟩ := ha.progress x pos
      exact ⟨.inl q,(left _ _ _ _ _).mpr hq⟩
    · obtain ⟨q,hq⟩ := hb.progress y (by omega)
      exact ⟨.inr q,(right _ _ _ _ _).mpr hq⟩

def blocks : List Nat → Process
  | [] => stack 0
  | n::ns => join (stack n) (blocks ns)

theorem blocks_ranked (ns : List Nat) : Ranked (blocks ns) := by
  induction ns with
  | nil => exact stack_ranked 0
  | cons n ns ih => exact join_ranked _ _ (stack_ranked n) ih

def work (n : Nat) := 2^n - 1
def load (ns : List Nat) := (ns.map work).sum

theorem blocks_cost (ns : List Nat) : (blocks ns).rank (blocks ns).start = load ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change Counter.rank n (Counter.initial n) + (blocks ns).rank (blocks ns).start = _
    rw [ih]
    simp only [load,List.map_cons,List.sum_cons,work]
    have := Counter.full_rank n
    omega

def Schedulable (ns : List Nat) (d : Nat) :=
  Possible (task (blocks ns)) ((blocks ns).cases (blocks ns).start) d

theorem checkpoint_law (ns : List Nat) (d : Nat) :
    Schedulable ns d ↔ load ns ≤ d := by
  rw [Schedulable,exact_time _ (blocks_ranked ns),blocks_cost]

theorem twenty :
    load [20] = 1048575 ∧ load [10,10] = 2046 ∧ load [5,5,5,5] = 124 ∧
    load [4,4,4,4,4] = 75 ∧ load (List.replicate 20 1) = 20 := by decide

end Delegation.Isolate
