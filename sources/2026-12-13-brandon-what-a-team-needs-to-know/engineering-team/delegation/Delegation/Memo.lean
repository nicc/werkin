import Delegation.Belief

/-!
A computed table of one row per possible belief. Iteration can stop at
a fixed point. No equality of functions is needed at run time. Correctness
of this acceleration is independent of the Bellman operator being used.
-/
namespace Delegation.Memo
open Experiment

variable {W V X : Type}

/-- An iteration that halts early when the next table equals the last. -/
def repeatUntil [DecidableEq X] (f : X → X) : Nat → X → X
  | 0,x => x
  | k+1,x =>
    let y := f x
    if x = y then x else repeatUntil f k y

def iter (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => f (iter f x n)

theorem shifts (f : X → X) (x : X) (n : Nat) :
    iter f (f x) n = iter f x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem early [DecidableEq X] (f : X → X) (x : X) (n : Nat) :
    repeatUntil f n x = iter f x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [repeatUntil,← shifts]
    by_cases cycle : x = f x
    · rw [if_pos cycle,← cycle,← ih]
      cases n with
      | zero => rfl
      | succ k => rw [repeatUntil,if_pos cycle]
    · rw [if_neg cycle,ih]

abbrev Table (W V : Type) := List (List W × V)

def record (test : List (List W)) (f : List W → V) : Table W V :=
  test.map fun ys => (ys,f ys)

def agrees [DecidableEq W] (xs ys : List W) :=
  xs.all ys.contains && ys.all xs.contains

theorem agrees_iff [DecidableEq W] (xs ys : List W) :
    agrees xs ys = true ↔ Same xs ys := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨a,b⟩ u => ⟨a u,b u⟩,fun h => ⟨fun u => (h u).mp,fun u => (h u).mpr⟩⟩

def lookup [DecidableEq W] (fallback : V) (table : Table W V) (xs : List W) :=
  ((table.find? (fun row => agrees xs row.1)).map Prod.snd).getD fallback

def Consistent (f : List W → V) := ∀ xs ys, Same xs ys → f xs = f ys

theorem gets [DecidableEq W] (fallback : V) {test : List (List W)} (cover : Covers test)
    {f : List W → V} (same : Consistent f) :
    lookup fallback (record test f) = f := by
  funext xs
  unfold lookup
  cases hit : (record test f).find? (fun row => agrees xs row.1) with
  | none =>
    obtain ⟨ys,mem,eq⟩ := cover xs
    have bad := List.find?_eq_none.mp hit (ys,f ys) (List.mem_map.mpr ⟨_,mem,rfl⟩)
    exact (bad ((agrees_iff _ _).mpr eq)).elim
  | some z =>
    obtain ⟨ok,l,r,eq,_⟩ := List.find?_eq_some_iff_append.mp hit
    have mem : z ∈ record test f := by rw [eq]; simp
    obtain ⟨ys,_,rfl⟩ := List.mem_map.mp mem
    exact (same _ _ ((agrees_iff _ _).mp ok)).symm

def refresh [DecidableEq W] (test : List (List W)) (fallback : V)
    (step : (List W → V) → List W → V) (table : Table W V) :=
  record test (step (lookup fallback table))

def evaluate [DecidableEq W] [DecidableEq V] (test : List (List W)) (fallback : V)
    (start : List W → V) (step : (List W → V) → List W → V) (depth : Nat) : List W → V :=
  lookup fallback
    (repeatUntil (refresh test fallback step) depth (record test start))

theorem table_eq [DecidableEq W] [DecidableEq V] {test : List (List W)}
    (cover : Covers test) (fallback : V)
    (run : Nat → List W → V) (step : (List W → V) → List W → V)
    (agreesAt : ∀ n, Consistent (run n))
    (recurs : ∀ n, step (run n) = run (n+1)) (depth : Nat) :
    evaluate test fallback (run 0) step depth = run depth := by
  have memo : ∀ k, iter (refresh test fallback step) (record test (run 0)) k =
      record test (run k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iter,ih,refresh,gets fallback cover (agreesAt _),recurs]
  rw [evaluate,early,memo,gets fallback cover (agreesAt _)]

end Delegation.Memo
