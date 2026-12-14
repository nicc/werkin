import Delegation.Release

/-! Integer search for validated closed frontiers. The runtime stops
once the two endpoints coincide. Equality with the declarative bounds
permits large request counts without enumerating all possible counts. -/
namespace Delegation.Bisection

def seek (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if hi ≤ lo then lo else
    let mid := (lo+hi+1)/2
    if test mid then seek test fuel mid hi else seek test fuel lo (mid-1)

theorem seek_spec {test : Nat → Bool} {value : Nat} (law : ∀ i, test i = true ↔ i ≤ value)
    (fuel lo hi : Nat) (l : lo ≤ value) (u : value ≤ hi) (size : hi-lo ≤ fuel) :
    seek test fuel lo hi = value := by
  induction fuel generalizing lo hi with
  | zero => rw [seek]; omega
  | succ fuel ih =>
    rw [seek]
    split
    · omega
    · simp only [law]
      split <;> apply ih <;> omega

def lastTrue (limit : Nat) (test : Nat → Bool) := seek test limit 0 limit

theorem last_true {test : Nat → Bool} {value limit : Nat}
    (law : ∀ i, test i = true ↔ i ≤ value) (bound : value ≤ limit) :
    lastTrue limit test = value :=
  seek_spec law limit _ _ (Nat.zero_le _) bound (by omega)

end Delegation.Bisection

namespace Delegation.Window

def top (n k : Nat) (bs : List Nat) :=
  Bisection.lastTrue n (fun m => decide (m ≤ n ∧ k*m ≤ credits m bs))

def bottom (n k : Nat) (bs : List Nat) :=
  n - top n (bs.length+1-k) (tokens n bs)

theorem top_eq (n k : Nat) (bs : List Nat) : top n k bs = upper n k bs := by
  apply Bisection.last_true _ (upper_spec n k bs).1
  intro m
  simp only [decide_eq_true_eq,upper_iff]

theorem bottom_eq (n k : Nat) (bs : List Nat) : bottom n k bs = lower n k bs := by
  rw [bottom,top_eq,lower]

theorem fast_interval {n : Nat} {bs : List Nat} (valid : Valid n bs) (k m : Nat) :
    Possible n k bs m ↔ bottom n k bs ≤ m ∧ m ≤ top n k bs := by
  rw [top_eq,bottom_eq,interval valid]

end Delegation.Window
