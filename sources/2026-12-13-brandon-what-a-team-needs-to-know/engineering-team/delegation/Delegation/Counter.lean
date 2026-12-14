import Delegation.Safeguard
import Delegation.Counting

/-!
A family of maintenance jobs. The hidden environment tracks one
unknown component i and one bit of local state. A command on component
q requires q to be pending and all lower components to be clear. It
clears q and invalidates the work on every lower component. Every
command produces the same acknowledgment.
-/
namespace Delegation.Counter
open Planner Experiment

abbrev Flag (n : Nat) := Fin n → Bool
abbrev Site (n : Nat) := Fin n × Bool

variable {n : Nat}

def rest (x : Flag (n+1)) : Flag n := fun i => x i.succ

def rank : (n : Nat) → Flag n → Nat
  | 0,_ => 0
  | k+1,x => 2 * rank k (rest x) + if x 0 then 1 else 0

def initial (n : Nat) : Flag n := fun _ => true

theorem full_rank (n : Nat) : rank n (initial n) + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank,Nat.pow_succ]
    change 2 * rank n (initial n) + 1 + 1 = 2^n * 2
    omega

theorem zero_iff (x : Flag n) : rank n x = 0 ↔ ∀ i, x i = false := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ n ih =>
    rw [rank]
    constructor
    · intro h
      have high := (ih (rest x)).mp (by omega)
      intro i
      refine Fin.cases ?_ (fun j => high j) i
      split at h <;> simp_all
    · intro h
      have high := (ih (rest x)).mpr (fun j => h j.succ)
      rw [high,h]
      rfl

def permitted (q i : Fin n) (flag : Bool) : Bool :=
  if i.val < q.val then !flag else if i.val = q.val then flag else true

def write (q i : Fin n) (flag : Bool) : Bool :=
  if i.val < q.val then true else if i.val = q.val then false else flag

def Ready (x : Flag n) (q : Fin n) := ∀ i, permitted q i (x i) = true
def change (x : Flag n) (q : Fin n) : Flag n := fun i => write q i (x i)

theorem first_ready (x : Flag (n+1)) : Ready x 0 ↔ x 0 = true := by
  constructor
  · exact fun h => h 0
  · intro low i
    refine Fin.cases low ?_ i
    intro j
    simp [permitted]

theorem later_ready (x : Flag (n+1)) (q : Fin n) :
    Ready x q.succ ↔ x 0 = false ∧ Ready (rest x) q := by
  constructor
  · intro h
    exact ⟨by simpa [permitted] using h 0,fun i => by
      simpa [rest,permitted] using h i.succ⟩
  · rintro ⟨low,high⟩ i
    refine Fin.cases (by simp [permitted,low]) ?_ i
    intro j
    simpa [rest,permitted] using high j

theorem write_low (x : Flag (n+1)) :
    change x 0 0 = false ∧ rest (change x 0) = rest x := by
  refine ⟨rfl,?_⟩
  funext j
  simp [rest,change,write]

theorem write_high (x : Flag (n+1)) (q : Fin n) :
    change x q.succ 0 = true ∧ rest (change x q.succ) = change (rest x) q := by
  refine ⟨by simp [change,write],?_⟩
  funext j
  simp [rest,change,write]

theorem decreases (x : Flag n) (q : Fin n) (ready : Ready x q) :
    rank n (change x q) + 1 = rank n x := by
  induction n with
  | zero => exact Fin.elim0 q
  | succ n ih =>
    revert ready
    refine Fin.cases ?_ ?_ q
    · intro low
      rw [rank,rank,(write_low x).1,(write_low x).2,(first_ready x).mp low]
      simp
    · intro i ready
      obtain ⟨low,high⟩ := (later_ready x i).mp ready
      have eq := ih (rest x) i high
      rw [rank,rank,(write_high x i).1,(write_high x i).2,low]
      simp
      omega

theorem can_move (x : Flag n) (pos : 0 < rank n x) : ∃ q, Ready x q := by
  induction n with
  | zero => simp [rank] at pos
  | succ n ih =>
    cases bit : x 0 with
    | true => exact ⟨0,(first_ready x).mpr bit⟩
    | false =>
      simp [rank,bit] at pos
      obtain ⟨q,hq⟩ := ih (rest x) pos
      exact ⟨q.succ,(later_ready x q).mpr ⟨bit,hq⟩⟩

end Delegation.Counter
