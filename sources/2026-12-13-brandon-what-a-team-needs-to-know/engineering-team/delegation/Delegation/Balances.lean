import Delegation.Linear

/-!
Flexible work consists of unit assignments, each of which can use any
account. A first-fit allocator consumes exactly the requested amount
whenever the sum of the available balances suffices.
-/
namespace Delegation.Balances
open Pareto Linear Load

variable {k : Nat}

def plus (p q : Cost k) : Cost k := fun i => p i + q i
def minus (p q : Cost k) : Cost k := fun i => p i - q i
def zero (k : Nat) : Cost k := fun _ => 0

theorem more {p q : Cost k} (h : Le p q) : mass p ≤ mass q :=
  mono (fun i _ => h i)

theorem add (p q : Cost k) : mass (plus p q) = mass p + mass q :=
  Sums.add _ _ _

theorem consume {p q : Cost k} (le : Le q p) :
    mass (minus p q) + mass q = mass p := by
  rw [← add]
  exact congrArg mass (funext fun i => Nat.sub_add_cancel (le i))

theorem empty (k : Nat) : mass (zero k) = 0 := (Sums.constant (List.finRange k) 0).trans (Nat.mul_zero _)

theorem refill (p q : Cost k) : Le q (plus p q) := fun _ => Nat.le_add_left _ _

def take (p : Cost k) : List (Fin k) → Nat → Cost k
  | [],_ => zero k
  | i::is,n => fun j => if i = j then min n (p i) else take p is (n - p i) j

theorem room (p : Cost k) (is : List (Fin k)) (n : Nat) : Le (take p is n) p := by
  induction is generalizing n with
  | nil => exact fun _ => Nat.zero_le _
  | cons i is ih =>
    intro j
    by_cases eq : i = j
    · subst j
      simpa [take] using (Nat.min_le_right n (p i))
    · simpa [take,eq] using ih (n - p i) j

theorem total_take (p : Cost k) {is : List (Fin k)} (distinct : is.Nodup) (n : Nat) :
    total is (take p is n) = min n (total is p) := by
  induction is generalizing n with
  | nil => simp [total]
  | cons i is ih =>
    obtain ⟨fresh,clean⟩ := List.nodup_cons.mp distinct
    change take p (i::is) n i + total is (take p (i::is) n) = min n (p i + total is p)
    have rest : total is (take p (i::is) n) = total is (take p is (n - p i)) := by
      apply Sums.congr
      intro j hj
      have ne : i ≠ j := fun e => fresh (e.symm ▸ hj)
      simp [take,ne]
    rw [rest,ih clean]
    simp [take]; omega

def fill (p : Cost k) (n : Nat) := take p (List.finRange _) n

theorem fits (p : Cost k) (n : Nat) : Le (fill p n) p := room _ _ _

theorem sufficient {p : Cost k} {n : Nat} (ok : n ≤ mass p) :
    mass (fill p n) = n :=
  (total_take p (Counting.distinct_fin _) n).trans (Nat.min_eq_left ok)

end Delegation.Balances
