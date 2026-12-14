import Delegation.Phase

/-!
On a full maintenance cycle, a sensor gives exactly one true reading.
It comes when p units are pending. Let q further deferrals reach the
cleanup point, so n = p+q. The worker sees only this bit, then chooses
the action and updates local memory. Start at a known marker.
-/
namespace Delegation.Beacon
open Compaction Energy

structure Reader (M : Type) where
  emit : M → Bool → Bool
  move : M → Bool → M

variable {M : Type} {p q : Nat}

def stock (n i : Nat) := state i (n-i)
def advance (n i : Nat) := if i = n then 0 else i+1

theorem forced {n i : Nat} (bound : i ≤ n) (q : Bool) :
    Can (game n) (stock n i) q false ↔ q = decide (i = n) := by
  rw [can]
  have a : pending (stock n i) = i := rfl
  have b : free (stock n i) = n-i := rfl
  rw [a,b]
  cases q <;> simp <;> omega

theorem stock_step {n i : Nat} (bound : i ≤ n) :
    step (game n) (stock n i) (decide (i=n)) false = stock n (advance n i) := by
  by_cases e : i = n
  · subst i
    simp [step,game,stock,state,advance,available,pair]
    funext j
    have possible : j = 0 ∨ j = 1 := by omega
    rcases possible with rfl|rfl <;> simp [pair]
  · simp [step,game,stock,state,advance,available,pair,e]
    funext j
    have possible : j = 0 ∨ j = 1 := by omega
    rcases possible with rfl|rfl <;> simp [pair] <;> omega

/-- Stock just before the i-th ordinary reading after the beacon. -/
def atZero (p q i : Nat) := if i < q then p+i+1 else i-q

theorem cycle (p q : Nat) :
    advance (p+q) p = atZero p q 0 ∧
    (∀ i, i < p+q → atZero p q i ≤ p+q ∧
      (atZero p q i = p+q ↔ i+1 = q) ∧
      advance (p+q) (atZero p q i) = atZero p q (i+1)) ∧
    atZero p q (p+q) = p := by
  unfold advance atZero
  refine ⟨?_,fun i hi => ?_,?_⟩ <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem actions (p q : Nat) (u : Bool) (v : Nat → Bool) :
    (Can (game (p+q)) (stock (p+q) p) u false ∧
     ∀ i, i < p+q → Can (game (p+q)) (stock (p+q) (atZero p q i)) (v i) false) ↔
    (u = decide (q = 0) ∧ ∀ i, i < p+q → v i = decide (i+1 = q)) := by
  rw [forced (by omega)]
  simp only [show (p = p+q) = (q = 0) by apply propext; omega]
  exact and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun hi => by
      obtain ⟨le,e,_⟩ := (cycle p q).2.1 i hi
      simp only [forced le,e]

def silent (a : Reader M) (m : M) : Nat → M
  | 0 => m
  | i+1 => a.move (silent a m i) false

def round (p q : Nat) (a : Reader M) (s : M) := silent a (a.move s true) (p+q)

def laps (p q : Nat) (a : Reader M) (s : M) : Nat → M
  | 0 => s
  | r+1 => round p q a (laps p q a s r)

def Correct (p q : Nat) (a : Reader M) (s : M) :=
  ∀ r, let start := laps p q a s r
       a.emit start true = decide (q = 0) ∧
       ∀ i, i < p+q → a.emit (silent a (a.move start true) i) false = decide (i+1 = q)

theorem same_future {a : Reader M} {s : M} {i j : Nat} (e : silent a s i = silent a s j)
    (d : Nat) : silent a s (i+d) = silent a s (j+d) := by
  induction d with
  | zero => exact e
  | succ d ih => exact congrArg (fun m => a.move m false) ih

def need (p q : Nat) := if p < q then q else q+1

theorem separation {a : Reader M} {s : M}
    (ok : ∀ i, i < p+q → a.emit (silent a s i) false = decide (i+1 = q))
    {i j : Nat} (lt : i < j) (hi : j < need p q) :
    silent a s i ≠ silent a s j := by
  intro e
  unfold need at hi
  by_cases before : j < q
  · have eq := same_future e (q-1-j)
    have h := ok (i+(q-1-j)) (by omega)
    rw [eq,ok _ (by omega),decide_eq_true (by omega : j+(q-1-j)+1=q),
      decide_eq_false (by omega : i+(q-1-j)+1≠q)] at h
    contradiction
  · split at hi
    · omega
    · have eq := same_future e (q-1-i)
      have h := ok (i+(q-1-i)) (by omega)
      rw [eq,ok _ (by omega),decide_eq_false (by omega : j+(q-1-i)+1≠q),
        decide_eq_true (by omega : i+(q-1-i)+1=q)] at h
      contradiction

theorem lower {m : Nat} {a : Reader (Fin m)} {s : Fin m} (ok : Correct p q a s) :
    need p q ≤ m := by
  let f := fun i : Fin (need p q) => silent a (a.move s true) i.val
  have distinct : ((List.finRange (need p q)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (Counting.distinct_fin _).imp
    intro i j ne same
    have e : silent a (a.move s true) i.val = silent a (a.move s true) j.val := same
    by_cases lt : i.val < j.val
    · exact separation (ok 0).2 lt j.isLt e
    · exact separation (ok 0).2 (by omega : j.val < i.val) i.isLt e.symm
  have := Counting.pair_ne_bound distinct
  rwa [List.length_map,List.length_finRange] at this

end Delegation.Beacon
