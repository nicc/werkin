import Delegation.Stars
import Delegation.Recovery

/-!
Order is invisible to a batch of payments that settles before all
flexible work. At full utilization every histogram is distinguishable.
The construction packs and unpacks exactly these equivalence classes.
-/
namespace Delegation.Batch
open Bits Pareto Linear Balances Stars Settlement

variable {k n b : Nat}

def tally {d : Nat} : List (Fin d) → Cost d
  | [] => zero _
  | i::xs => plus (focus 1 i) (tally xs)

theorem mass_one {d : Nat} (i : Fin d) : mass (focus 1 i) = 1 :=
  Sums.spike (Counting.distinct_fin d) (Counting.all_fin i) (fun _ => 1)

theorem counted {d : Nat} (xs : List (Fin d)) : mass (tally xs) = xs.length := by
  induction xs with
  | nil => exact empty _
  | cons i is ih => rw [tally,add,mass_one,ih,List.length_cons,Nat.add_comm]

theorem realizes {d : Nat} (v : Cost d) : ∃ xs, tally xs = v := by
  suffices ∀ n (u : Cost d), mass u = n → ∃ xs, tally xs = u from this _ _ rfl
  intro m
  induction m with
  | zero =>
    intro u eq
    exact ⟨[],equal (x := zero d) (fun i => Nat.zero_le _) ((empty d).trans eq.symm)⟩
  | succ n ih =>
    intro u eq
    have pos : ∃ i, 0 < u i := by
      apply Classical.byContradiction
      intro bad
      have all : u = zero d := funext fun i => Nat.eq_zero_of_not_pos (fun h => bad ⟨i,h⟩)
      rw [all,empty] at eq
      omega
    obtain ⟨i,hi⟩ := pos
    have fit : Le (focus 1 i) u := by
      intro j
      by_cases same : i = j
      · simpa [focus,← same] using hi
      · simp [focus,same]
    have sum := consume fit
    rw [mass_one,eq] at sum
    obtain ⟨xs,h⟩ := ih _ (Nat.succ.inj sum)
    refine ⟨i::xs,?_⟩
    rw [tally,h]
    exact funext (fun j => Nat.add_sub_of_le (fit j))

abbrev Events (k n : Nat) := {xs : List (Fin (k+1)) // xs.length = n}
def cost (xs : Events k n) := tally xs.val

theorem length (xs : Events k n) : mass (cost xs) = n :=
  (counted _).trans xs.property

theorem every {v : Cost (k+1)} (sum : mass v = n) : ∃ xs : Events k n, cost xs = v := by
  obtain ⟨xs,eq⟩ := realizes v
  exact ⟨⟨xs,(counted xs).symm.trans ((congrArg mass eq).trans sum)⟩,eq⟩

def dispatch (k n b : Nat) : Job (k+1) (Events k n) (Events k n → Bits b) (Bits b) where
  credit := spread _ n
  flexible := k*n
  charge _ := cost
  report f := f

theorem bounded (k n b : Nat) : Bounded (dispatch k n b) := by
  intro _ xs i
  exact Nat.le_trans (Sums.item (cost xs) (Counting.all_fin i)) (Nat.le_of_eq (length xs))

theorem tight (k n b : Nat) : Tight (dispatch k n b) := by
  intro _ xs
  change mass (cost xs) + k * n = Load.total (List.finRange (k+1)) (fun _ => n)
  rw [length,Sums.constant,List.length_finRange,Nat.succ_mul,Nat.add_comm]

def write (b : Nat) (xs : Events k n) : Bits b :=
  Combinations.pack (n+k) k b (string (n+k) k (cost xs))

def read (k n b : Nat) (z : Bits b) : Cost (k+1) :=
  counts (n+k) k (Combinations.read (n+k) k b z)

theorem roundtrip (room : choose (n+k) k ≤ 2^b) (xs : Events k n) :
    read k n b (write b xs) = cost xs := by
  obtain ⟨w,r⟩ := unpacked (v := cost xs) (n := n+k) (by rw [length])
  rw [read,write,Combinations.roundtrip room w,r]

theorem necessary (can : Decodes (dispatch k n b)) : choose (n+k) k ≤ 2^b := by
  obtain ⟨s,f,h⟩ := can
  let valid := fun (x : Bits (n+k)) => weight (n+k) x = k
  have lift (x : Bits (n+k)) (ok : valid x) :
      ∃ u : Events k n, cost u = counts (n+k) k x :=
    every (Nat.add_right_cancel (packed ok).1)
  let rep := fun x => if hx : weight (n+k) x = k then s (Classical.choose (lift x hx))
    else tab b (fun _ => false)
  have revert (x : Bits (n+k)) (ok : valid x) : string (n+k) k (f (rep x)) = x := by
    have back : f (s (Classical.choose (lift x ok))) = cost (Classical.choose (lift x ok)) := h _
    have eq : rep x = s (Classical.choose (lift x ok)) := dif_pos ok
    rw [eq,back,Classical.choose_spec (lift x ok),(packed ok).2]
  apply Combinations.converse rep
  intro x y hx hy eq
  exact (revert x hx).symm.trans ((congrArg (fun z => string (n+k) k (f z)) eq).trans (revert y hy))

theorem exact (k n b : Nat) (x : Cost (k+1)) :
    Lasts (dispatch k n b) x ↔ choose (n+k) k ≤ 2^b := by
  let xs : Events k n := ⟨List.replicate n 0,List.length_replicate⟩
  rw [recovery _ (bounded _ _ _) (tight _ _ _) (write b) xs]
  exact ⟨necessary,fun h => ⟨write b,read k n b,roundtrip h⟩⟩

end Delegation.Batch
