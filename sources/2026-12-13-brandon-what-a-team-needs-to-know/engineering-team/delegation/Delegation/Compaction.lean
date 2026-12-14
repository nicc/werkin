import Delegation.Controller
import Delegation.Counting

/-!
A one-mode maintenance process. Defer one unit, or convert n accumulated
units back into free slots. No partial conversion is possible. The
feedback stream contains no information about balances.
-/
namespace Delegation.Compaction
open Dickson Energy

abbrev State := Position 1 2

def pair (a b : Nat) : Pareto.Cost 2 := fun i => if i.val = 0 then a else b

def state (pending free : Nat) : State := ⟨0,pair pending free⟩

def game (n : Nat) : Work 1 2 Bool where
  menu _ := [false,true]
  result _ q _ := if q then ⟨0,pair 0 n,pair n 0⟩ else ⟨0,pair 1 0,pair 0 1⟩

def pending (x : State) := x.balance 0
def free (x : State) := x.balance 1
def total (x : State) := pending x + free x

variable {n m : Nat} {x : State}

theorem can (n : Nat) (x : State) (q b : Bool) :
    Can (game n) x q b ↔ if q then n ≤ pending x else 1 ≤ free x := by
  constructor
  · intro h
    cases q
    · exact Nat.le_trans (h 1) (Nat.le_refl _)
    · exact Nat.le_trans (h 0) (Nat.le_refl _)
  · intro h i
    have casesI : i = 0 ∨ i = 1 := by omega
    rcases casesI with rfl|rfl <;> cases q <;>
      simp [pending,free,game,pair,Energy.available] at * <;> assumption

theorem effect (n : Nat) (x : State) (q b : Bool) :
    pending (step (game n) x q b) = (if q then pending x - n else pending x + 1) ∧
    free (step (game n) x q b) = (if q then free x + n else free x - 1) := by
  cases q <;> simp [pending,free,step,game,pair,available]

theorem conserved {q b : Bool} (ok : Can (game n) x q b) :
    total (step (game n) x q b) = total x := by
  rw [can] at ok
  unfold total
  rw [(effect _ _ _ _).1,(effect _ _ _ _).2]
  cases q <;> simp at * <;> omega

theorem shortfall (small : total x < n) {t : Nat} (alive : Alive (game n) t x) :
    t ≤ free x := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    obtain ⟨q,_,valid⟩ := alive
    obtain ⟨ok,rest⟩ := valid false
    have same := conserved ok
    have le := ih (by omega) rest
    rw [can] at ok
    rw [(effect _ _ _ _).2] at le
    unfold total at small
    cases q <;> simp at ok le <;> omega

def wheel {n m : Nat} (fits : n+1 ≤ m) : Machine (Fin m) Bool where
  action i := decide (n ≤ i.val)
  next i _ := if h : i.val < n then ⟨i.val+1,by omega⟩ else ⟨0,by omega⟩

def Tracks (n : Nat) (i : Fin m) (x : State) :=
  i.val ≤ n ∧ i.val ≤ pending x ∧ n ≤ i.val + free x

theorem drive {i : Fin m} (fits : n+1 ≤ m) (ok : Tracks n i x) :
    Keeps (game n) (wheel fits) i x := by
  intro t
  induction t generalizing x i with
  | zero => trivial
  | succ t ih =>
    constructor
    · simp [game]
    intro b
    have next := effect n x ((wheel fits).action i) b
    refine ⟨?_,ih ?_⟩
    · rw [can]
      simp only [wheel,decide_eq_true_eq]
      unfold Tracks at ok
      split <;> omega
    · unfold Tracks at *
      rw [next.1,next.2]
      simp only [wheel,decide_eq_true_eq]
      split <;> simp <;> split <;> omega

theorem realize (stock : n ≤ total x) (fits : n+1 ≤ m) :
    ∃ a : Machine (Fin m) Bool, ∃ i, Keeps (game n) a i x := by
  unfold total at stock
  let i : Fin m := ⟨min n (pending x),by omega⟩
  exact ⟨wheel fits,i,drive fits (by unfold Tracks; dsimp [i]; omega)⟩

theorem enough (n : Nat) (x : State) : Energy.Finite (game n) x ↔ n ≤ total x := by
  constructor
  · intro yes
    apply Nat.le_of_not_gt
    intro small
    have possible := (compact _ _).mp yes (free x + 1)
    have := shortfall small possible
    omega
  · exact fun stock => ⟨n+1,realize stock (Nat.le_refl _)⟩

end Delegation.Compaction
