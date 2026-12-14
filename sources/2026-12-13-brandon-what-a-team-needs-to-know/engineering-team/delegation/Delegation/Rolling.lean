import Delegation.Pascal
import Delegation.Memory

/-!
A rolling incident threshold. Bits are newest first. The worker
must report after every input, with no access to the outgoing event.
-/
namespace Delegation.Rolling
open Bits Memory

def digit (b : Bool) : Nat := if b then 1 else 0

def shift : (n : Nat) → Bits n → Bool → Bits n
  | 0,_,_ => ()
  | n+1,(h,x),b => (b,shift n x h)

/-- Current observations still in the window after t arrivals. -/
def retained : (n : Nat) → Bits n → Nat → Nat
  | 0,_,_ => 0
  | n+1,(h,x),t => if t ≤ n then retained n x t + digit h else 0

theorem limit (n : Nat) (x : Bits n) (t : Nat) : retained n x t ≤ n-t := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨h,x⟩ := x
    have := ih x
    rw [retained,digit]
    split <;> (try split) <;> omega

theorem expired {n t : Nat} (x : Bits n) (le : n ≤ t) : retained n x t = 0 := by
  have := limit n x t
  omega

theorem now (n : Nat) (x : Bits n) : retained n x 0 = weight n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨h,x⟩ := x
    cases h <;> simp [retained,weight,digit,ih]

theorem arrives {n t : Nat} (x : Bits n) (b : Bool) (inside : t < n) :
    retained n (shift n x b) t = retained n x (t+1) + digit b := by
  induction n generalizing t b with
  | zero => omega
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨h,x⟩ := x
    rw [shift,retained,if_pos (by omega : t ≤ n),retained]
    split
    · rw [ih x h (by omega)]
    · rw [expired _ (by omega : n ≤ t),Nat.zero_add]

def alarm (n k : Nat) : Machine (Bits n) Bool Bool where
  advance := shift n
  report x := decide (k ≤ weight n x)

/-- Future traces reduce to their length and number of positive bits
until the initial window has expired. -/
def Same (n k : Nat) (x y : Bits n) :=
  ∀ t, t ≤ n → ∀ u, u ≤ t → (k ≤ retained n x t + u ↔ k ≤ retained n y t + u)

theorem next {n k : Nat} {x y : Bits n} (same : Same n k x y) (b : Bool) :
    Same n k (shift n x b) (shift n y b) := by
  intro t ht u hu
  by_cases last : n ≤ t
  · rw [expired _ last,expired _ last]
  rw [arrives x b (by omega),arrives y b (by omega),Nat.add_assoc,Nat.add_assoc]
  exact same (t+1) (by omega) (digit b + u) (by unfold digit; split <;> omega)

theorem present {n k : Nat} {x y : Bits n} (same : Same n k x y) :
    (alarm n k).report x = (alarm n k).report y := by
  have h := same 0 (Nat.zero_le _) 0 (Nat.le_refl _)
  simp only [now,Nat.add_zero] at h
  simp [alarm,h]

theorem indistinguishable {n k : Nat} {x y : Bits n} (same : Same n k x y) :
    Equivalent (alarm n k) x y := by
  funext es
  induction es generalizing x y with
  | nil => exact present same
  | cons e es ih => exact ih (next same e)

theorem observable {n k : Nat} {x y : Bits n} (eq : Equivalent (alarm n k) x y) :
    Same n k x y := by
  intro t
  induction t generalizing x y with
  | zero =>
    intro _ u le
    have zero : u = 0 := by omega
    simpa [alarm,zero,now] using today _ eq
  | succ t ih =>
    intro ht u hu
    cases u with
    | zero =>
      have h := ih (tomorrow _ eq false) (by omega) 0 (Nat.zero_le _)
      change (k ≤ retained n (shift n x false) t + 0 ↔
        k ≤ retained n (shift n y false) t + 0) at h
      simpa [arrives x false ht,arrives y false ht,digit] using h
    | succ u =>
      have h := ih (tomorrow _ eq true) (by omega) u (by omega)
      change (k ≤ retained n (shift n x true) t + u ↔
        k ≤ retained n (shift n y true) t + u) at h
      rw [arrives x true ht,arrives y true ht] at h
      unfold digit at h
      simp only [if_true] at h
      omega

theorem signature (n k : Nat) (x y : Bits n) :
    Equivalent (alarm n k) x y ↔ Same n k x y :=
  ⟨observable,indistinguishable⟩

end Delegation.Rolling
