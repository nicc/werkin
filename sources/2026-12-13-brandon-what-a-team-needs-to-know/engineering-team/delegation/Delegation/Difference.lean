import Delegation.Minimize
import Delegation.Memo

/-!
Array implementation for finite state indices. The table associates
each pair with a shortest distinguishing event sequence, if any.
-/
namespace Delegation.Suffix
open Memory
variable {n : Nat} {E Y : Type}

abbrev Matrix (E : Type) := Array (Array (Option (List E)))

def tabulate (f : Tests (Fin n) E) : Matrix E :=
  Array.ofFn fun i => Array.ofFn (f i)

def cell (m : Matrix E) : Tests (Fin n) E := fun i j =>
  ((m[i.val]?.getD #[])[j.val]?).getD none

theorem at_index (f : Tests (Fin n) E) : cell (tabulate f) = f := by
  funext i j
  simp [cell,tabulate,Array.getElem?_ofFn,i.isLt,j.isLt]

variable (t : Machine (Fin n) E Y) (c : Catalog (Fin n) E) [DecidableEq E] [DecidableEq Y]

def step (m : Matrix E) := tabulate (refine t c (cell m))

def matrix : Matrix E := Memo.repeatUntil (step t c) (horizon t c) (tabulate (witness t c 0))

theorem fast : cell (matrix t c) = exampleFor t c := by
  have same (d : Nat) : Memo.iter (step t c) (tabulate (witness t c 0)) d =
      tabulate (witness t c d) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Memo.iter,ih,step,at_index]; rfl
  rw [matrix,Memo.early,same,at_index]
  rfl

def relationOf (m : Matrix E) (valid : cell m = exampleFor t c) : Classes.Relation (Fin n) where
  link x y := (cell m x y).isNone
  reflexive x := by rw [valid]; exact (final t c).reflexive x
  symmetric := by
    intro x y h
    rw [valid] at h ⊢
    exact (final t c).symmetric (x := x) (y := y) h
  transitive := by
    intro x y z h l
    rw [valid] at h l ⊢
    exact (final t c).transitive (x := x) (y := y) (z := z) h l

def cached := relationOf t c (matrix t c) (fast t c)

theorem cached_correct (x y : Fin n) :
    (cached t c).link x y = true ↔ Equivalent t x y := by
  change (cell (matrix t c) x y).isNone = true ↔ _
  rw [fast,Option.isNone_iff_eq_none,test_iff]

def selected := Classes.reps (cached t c) c.states

theorem table_number (fallback : Fin n) (b : Nat) :
    Fits t b ↔ (selected t c).length ≤ 2^b :=
  (Classes.numbering (cached t c) t _ fallback c.allS (cached_correct t c)).bits b

theorem table_size (fallback : Fin n) (m : Nat) :
    Size t m ↔ (selected t c).length ≤ m :=
  (Classes.numbering (cached t c) t _ fallback c.allS (cached_correct t c)).states m

end Delegation.Suffix
