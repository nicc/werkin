import Delegation.RecordChoice

/-! An executable representation at a chosen width b. A variable
length prefix is kept for clarity. Its number of *distinct values*
is optimal at the synthesized b, regardless of the byte layout. -/
namespace Delegation.Renewal
open Rehearsal First

def save (n b : Nat) (x : Run) := (List.range (span n b x)).map x
def read (xs : List Bool) : Run := fun i => xs[i]?.getD false
def update (n b : Nat) (xs : List Bool) (e : Bool) := save n b (push (read xs) e)
def report (n : Nat) (xs : List Bool) := binary n (read xs)

variable {n b : Nat} {x y : Run}

theorem retained (n b : Nat) (x : Run) : Before (span n b x) x (read (save n b x)) := by
  intro j l
  have i : j < (List.range (span n b x)).length := by simpa
  simp [read,save,List.getElem?_eq_getElem i]

theorem size (h : Before b x y) : span n b x = span n b y := by
  have a : first b x = first b y := extend (k := 0) (by omega) rfl (fun j _ => h j)
  simp [span,wait,a]

theorem same_save : save n b x = save n b y ↔ Before (span n b x) x y := by
  constructor
  · intro h
    have len : span n b x = span n b y := by simpa [save] using congrArg List.length h
    have a := retained n b y
    rw [← h,← len] at a
    exact chain (retained n b x) (reverse a)
  · intro h
    have l := size (n := n) (b := b) (x := x) (y := y)
      (fun i p => h i (by unfold span; omega))
    unfold save
    rw [← l]
    exact List.map_congr_left (fun _ m => h _ (List.mem_range.mp m))

theorem faithful (le : b ≤ n) : save n b x = save n b y ↔ Required n b (binary n) x y :=
  same_save.trans (length_rule le).symm

theorem fresh (le : b ≤ n) (x : Run) (e : Bool) :
    update n b (save n b x) e = save n b (push x e) := by
  have eq := (length_rule le).mpr (retained n b x)
  symm
  exact (faithful le).mpr (fun es => eq (e::es))

theorem accurate (le : b ≤ n) (x : Run) : report n (save n b x) = binary n x := by
  have eq := (length_rule le).mpr (retained n b x)
  exact (decisive (uses n) ((record le).mp (eq []))).symm

theorem continuing (le : b ≤ n) (x : Run) (es : List Bool) :
    es.foldl (update n b) (save n b x) = save n b (es.foldl push x) := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,List.foldl_cons,fresh le,ih]

theorem attained (n : Nat) :
    Price (fun x y => save n (choose n 0) x = save n (choose n 0) y) (minimum n) := by
  have le : choose n 0 ≤ n := (best n 0).2.1
  unfold minimum
  rw [← closed]
  exact transfer (fun _ _ => faithful le) (all_clear le)

end Delegation.Renewal
