import Delegation.Unmarked
import Delegation.Storage

/-!
Exact memory and complete executable tables for comparison. The
unlabeled worker may choose a full counter if that takes fewer states.
-/
namespace Delegation.Blink
open Beacon Notice

variable {n r m : Nat}

def initial (room : n+1 ≤ m) : Fin m := ⟨0,by omega⟩

theorem ticks (room : n+1 ≤ m) (r : Nat) (w : Wave) (i : Nat) :
    (run (blind (Pulse.clock room r)) (initial room) w i).val = i%(n+1) := by
  induction i with
  | zero => exact (Nat.zero_mod _).symm
  | succ i ih =>
    change ((run (blind (Pulse.clock room r)) (initial room) w i).val + 1) % (n+1) = _
    rw [ih,Nat.mod_add_mod]

theorem counter (room : n+1 ≤ m) (r : Nat) :
    Always n r (blind (Pulse.clock room r)) (initial room) := by
  intro schedule _ j i hi
  have init : Notice.laps n (blind (Pulse.clock room r)) (initial room) schedule j = initial room := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Notice.laps,ih]
      apply Fin.ext
      rw [ticks,Nat.mod_self]
      rfl
  rw [init]
  change decide ((run (blind (Pulse.clock room r)) (initial room) (schedule j) i).val = r) = _
  rw [ticks,Nat.mod_eq_of_lt (by omega)]

def size (n r : Nat) := min (n+1) (2*r+1)

theorem exact (le : r ≤ n) (m : Nat) :
    (∃ a : Reader (Fin m), ∃ s, Always n r (blind a) s) ↔ size n r ≤ m := by
  constructor
  · rintro ⟨_,_,ok⟩
    exact lower ok le
  · intro room
    unfold size at room
    by_cases useClock : n+1 ≤ m
    · exact ⟨_,_,counter useClock r⟩
    · exact ⟨_,_,success le (show 2*r+1 ≤ m by omega)⟩

def controller (n r : Nat) : Reader (Fin (size n r)) :=
  if h : n+1 ≤ size n r then Pulse.clock h r
  else worker (r := r) n (by unfold size at *; omega)

theorem optimal (le : r ≤ n) :
    Always n r (blind (controller n r)) ⟨0,by unfold size; omega⟩ := by
  rw [controller]
  split
  · rename_i h; exact counter h _
  · exact success le (show 2*r+1 ≤ size n r by unfold size at *; omega)

theorem extra_bit (n r : Nat) :
    digits (size n r) ≤ digits (r+1) + 1 := by
  have enough : r+1 ≤ 2^digits (r+1) := (digits_iff _ _).mp (Nat.le_refl _)
  rw [digits_iff,Nat.pow_succ,size]
  omega

theorem loss {n r b : Nat} (long : 2*r ≤ n) (small : r+1 ≤ 2^b)
    (room : 2^b < 2*r+1) :
    (∃ a : Device (Fin (2^b)), ∃ s, Always n r a s) ∧
    ¬∃ a : Reader (Fin (2^b)), ∃ s, Always n r (blind a) s := by
  rw [Notice.exact (by omega),exact (by omega),size]
  omega

end Delegation.Blink
