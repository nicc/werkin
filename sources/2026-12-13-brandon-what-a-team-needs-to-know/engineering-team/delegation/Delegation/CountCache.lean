import Delegation.CountUpper
import Delegation.Intervals

/-!
The specification enumerates all replies. At execution time the array
in row b adds two adjacent entries in row b-1, counting the two
possible values of one more observation. Rows for a given residual
size can be shared across all initial sizes and previous counts.
-/
namespace Delegation.Symmetric.Cache
open Thresholds Retool

abbrev Row := Array Nat
abbrev Plane (X : Type) := Array (Array X)
abbrev Policy := Plane (Nat × Nat)

def entry {X : Type} (a : Array X) (i : Nat) (fallback : X) := a[i]?.getD fallback
def tab {X : Type} (n : Nat) (f : Nat → X) : Array X :=
  Array.ofFn fun j : Fin (n+1) => f j.val

theorem fetch {X : Type} {i n : Nat} (le : i ≤ n) (f : Nat → X) (x : X) :
    entry (tab n f) i x = f i := by
  simp [entry,tab,Array.getElem?_ofFn,show i < n+1 by omega]

def pair (n : Nat) (r : Row) : Row :=
  tab n fun i => entry r i 0 + entry r (i+1) 0

def triangle (n : Nat) (seed : Row) : Nat → Plane Nat
  | 0 => #[seed]
  | b+1 =>
    let a := triangle n seed b
    a.push (pair (n-(b+1)) (entry a b #[]))

theorem rows (n b : Nat) (seed : Row) : (triangle n seed b).size = b+1 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [triangle,ih]

theorem keep {b j : Nat} (le : j ≤ b) (n : Nat) (z : Row) :
    entry (triangle n z b) j #[] = entry (triangle n z j) j #[] := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero le]
  | succ b ih =>
    by_cases e : j = b+1
    · rw [e]
    · rw [triangle]
      simp only [entry,Array.getElem?_push,rows,if_neg e]
      exact ih (by omega)

theorem next (n b : Nat) (z : Row) :
    entry (triangle n z (b+1)) (b+1) #[] =
      pair (n-(b+1)) (entry (triangle n z b) b #[]) := by
  rw [triangle]
  simp only [entry,Array.getElem?_push,rows,if_true,Option.getD_some]

def score (p : Policy) (r j : Nat) := entry (entry p r #[]) j (0,1)

def Built (N d : Nat) (K : Keys) (p : Policy) :=
  ∀ r j, r+j ≤ N → score p r j = plan d r (offset K j)

def seed (N : Nat) (p : Policy) (r : Nat) :=
  tab (N-r) fun j => (score p r j).2

def curves (N : Nat) (p : Policy) :=
  tab N fun r => triangle (N-r) (seed N p r) (N-r)

def atPoint (a : Array (Plane Nat)) (r b j : Nat) :=
  entry (entry (entry a r #[]) b #[]) j 0

variable {N d r b j : Nat} {p : Policy} {K : Keys}

theorem pascal (h : Built N d K p) (fits : r+b+j ≤ N) :
    entry (entry (triangle (N-r) (seed N p r) b) b #[]) j 0 =
      fan b (offset K j) (cost d r) := by
  induction b generalizing j with
  | zero =>
    change entry (seed N p r) j 0 = cost d r (offset K j)
    rw [seed,fetch (by omega : j ≤ N-r),h _ _ (by omega)]
    rfl
  | succ b ih =>
    rw [next,pair,fetch (by omega : j ≤ N-r-(b+1)),ih (by omega),ih (by omega),fan]
    have eq : lower (offset K j) = offset K (j+1) := by
      funext l
      rw [lower,offset,offset,show l+1+j = l+(j+1) by omega]
    rw [eq]

theorem point (h : Built N d K p) (fits : r+b+j ≤ N) :
    atPoint (curves N p) r b j = fan b (offset K j) (cost d r) := by
  rw [atPoint,curves,fetch (by omega : r ≤ N),keep (by omega : b ≤ N-r)]
  exact pascal h fits

end Delegation.Symmetric.Cache
