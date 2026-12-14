import Delegation.Suffix

/-!
The distinguishing horizon is at most the number of hidden states
minus the number of different answers already visible. A long minimal
distinguishing future conversely forces additional internal memory.
-/
namespace Delegation.Suffix
open Memory

variable {S E Y : Type} (t : Machine S E Y) (c : Catalog S E) [DecidableEq Y]

def visible := (classes t c 0).length
def horizon := c.states.length - visible t c

theorem upper (d : Nat) : (classes t c d).length ≤ c.states.length :=
  (Classes.included _ _).length_le

theorem growing {x y : S} (future : ¬ Equivalent t x y) (k : Nat) (today : Similar t k x y) :
    visible t c + k + 1 ≤ (classes t c (k+1)).length := by
  induction k with
  | zero =>
    have le := (nesting t c 0).length_le
    exact Nat.lt_of_le_of_ne le (fun eq => future (stable t c eq x y today))
  | succ k ih =>
    have prev := ih (fun es le => today es (by omega))
    have le := (nesting t c (k+1)).length_le
    have strict : (classes t c (k+1)).length ≠ (classes t c (k+1+1)).length :=
      fun eq => future (stable t c eq x y today)
    omega

theorem complete (x y : S) : Similar t (horizon t c) x y ↔ Equivalent t x y := by
  constructor
  · intro near
    apply Classical.byContradiction
    intro apart
    have forced := growing t c apart _ near
    have maxCount := upper t c (horizon t c + 1)
    unfold horizon at forced maxCount
    omega
  · exact fun eq es _ => congrFun eq es

def exampleFor := witness t c (horizon t c)
def final := relation t c (horizon t c)
def keep := classes t c (horizon t c)

theorem test_iff (x y : S) : exampleFor t c x y = none ↔ Equivalent t x y :=
  (none_iff _ _ _ _ _).trans (complete _ _ _ _)

theorem final_correct (x y : S) : (final t c).link x y = true ↔ Equivalent t x y :=
  (link _ _ _ _ _).trans (complete _ _ _ _)

theorem monotone (d m : Nat) (le : d ≤ m) :
    (classes t c d).length ≤ (classes t c m).length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (ih (by omega)) (nesting t c (d+k)).length_le

theorem memory_from_delay {x y : S} {es : List E}
    (found : exampleFor t c x y = some es) :
    visible t c + es.length ≤ (keep t c).length := by
  obtain ⟨le,dist,minimal⟩ := shortest t c found
  have never : ¬ Equivalent t x y := fun eq => dist (congrFun eq _)
  apply Nat.le_trans _ (monotone t c es.length _ le)
  cases len : es.length with
  | zero => exact Nat.le_refl _
  | succ d =>
    apply growing t c never d
    intro us short
    apply Classical.byContradiction
    intro ne
    have := minimal us ne
    omega

def numbering (fallback : S) : Numbering t (keep t c).length :=
  Classes.numbering (final t c) _ _ fallback c.allS (final_correct _ _)

theorem exact_memory (fallback : S) (m : Nat) :
    Size t m ↔ (keep t c).length ≤ m := (numbering t c fallback).states m

theorem exact_bits (fallback : S) (b : Nat) :
    Fits t b ↔ (keep t c).length ≤ 2^b := (numbering t c fallback).bits b

theorem lower_from_pair {x y : S} {es : List E}
    (found : exampleFor t c x y = some es) {b : Nat} (works : Fits t b) :
    visible t c + es.length ≤ 2^b :=
  Nat.le_trans (memory_from_delay t c found) ((exact_bits t c x b).mp works)

end Delegation.Suffix
