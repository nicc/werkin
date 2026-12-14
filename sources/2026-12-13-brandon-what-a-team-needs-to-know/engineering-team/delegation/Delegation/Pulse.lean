import Delegation.Offset

/-!
Full infinite-stream semantics for a single pulse in a periodic job.
Time zero is the first marker. Cleanup is due q steps later and repeats
every n+1 steps. The signal is read before the worker chooses the action.
-/
namespace Delegation.Pulse
open Beacon
variable {M : Type}

def signal (n t : Nat) := decide (t % (n+1) = 0)

def memory (a : Reader M) (s : M) (bits : Nat → Bool) : Nat → M
  | 0 => s
  | t+1 => a.move (memory a s bits t) (bits t)

def CorrectOn (n q : Nat) (a : Reader M) (s : M) (bits : Nat → Bool) :=
  ∀ t, a.emit (memory a s bits t) (bits t) = decide (t % (n+1) = q)

theorem silence (a : Reader M) (s : M) (bits : Nat → Bool) (start len : Nat)
    (zeros : ∀ i, i < len → bits (start+i) = false) :
    memory a s bits (start+len) = silent a (memory a s bits start) len := by
  induction len with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,memory,zeros _ (by omega),ih (fun i h => zeros _ (by omega)),silent]

theorem after_start (a : Reader M) (s : M) (n r i : Nat) (le : i ≤ n) :
    memory a s (signal n) ((n+1)*r+1+i) =
      silent a (a.move (memory a s (signal n) ((n+1)*r)) true) i := by
  have quiet (j : Nat) (lt : j < i) : signal n ((n+1)*r+1+j) = false := by
    rw [signal,show (n+1)*r+1+j = 1+j+(n+1)*r by omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),decide_eq_false (by omega)]
  have hit : signal n ((n+1)*r) = true := by
    rw [signal,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)]
    rfl
  rw [silence a s _ _ i quiet,memory,hit]

theorem rounds (a : Reader M) (s : M) (p q r : Nat) :
    memory a s (signal (p+q)) ((p+q+1)*r) = laps p q a s r := by
  induction r with
  | zero => rw [Nat.mul_zero]; rfl
  | succ r ih =>
    rw [Nat.mul_succ,show (p+q+1)*r+(p+q+1) = (p+q+1)*r+1+(p+q) by omega,
      after_start _ _ _ _ _ (Nat.le_refl _),ih]
    rfl

theorem align (a : Reader M) (s : M) (p q : Nat) :
    CorrectOn (p+q) q a s (signal (p+q)) ↔ Correct p q a s := by
  have beacon (r : Nat) : signal (p+q) ((p+q+1)*r) = true := by
    rw [signal,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)]
    rfl
  have pos (r i : Nat) (lt : i < p+q) :
      ((p+q+1)*r+1+i) % (p+q+1) = i+1 := by
    rw [show (p+q+1)*r+1+i=i+1+(p+q+1)*r by omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have low (r i : Nat) (lt : i < p+q) :
      signal (p+q) ((p+q+1)*r+1+i) = false := by
    rw [signal,pos _ _ lt,decide_eq_false (by omega)]
  constructor
  · intro ok r
    constructor
    · have h := ok ((p+q+1)*r)
      rw [rounds,beacon,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)] at h
      simpa only [eq_comm (a := q)] using h
    · intro i hi
      have h := ok ((p+q+1)*r+1+i)
      rw [after_start _ _ _ _ _ (by omega),rounds,low _ _ hi,pos _ _ hi] at h
      exact h
  · intro ok t
    let r := t/(p+q+1)
    let i := t%(p+q+1)
    have eq : i+(p+q+1)*r = t := Nat.mod_add_div _ _
    have bound : i < p+q+1 := Nat.mod_lt _ (by omega)
    by_cases initial : i = 0
    · rw [show t=(p+q+1)*r by omega,rounds,beacon,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)]
      simpa only [eq_comm (a := q)] using (ok r).1
    · rw [show t=(p+q+1)*r+1+(i-1) by omega,after_start _ _ _ _ _ (by omega),
        rounds,low _ _ (by omega),pos _ _ (by omega)]
      exact (ok r).2 _ (by omega)

end Delegation.Pulse
