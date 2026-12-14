import Delegation.PrefixPrices

/-! Exact prices for an all-clear record that must remain usable
as the same record after every arrival, with no reread. -/
namespace Delegation.Renewal
open First

variable {r b n c : Nat} {x y : Run}

def price (r : Nat) : Nat → Nat
  | 0 => 2^r
  | b+1 => price r b + 2^max b (r-1)

theorem missed (x : Run) (b : Nat) : first (b+1) (push x false) = first b x + 1 := by
  obtain ⟨l,clear,last⟩ := meaning b x
  apply unique (meaning _ _)
  refine ⟨by omega,?_,fun h => last (by omega)⟩
  rintro (_|i) h
  · rfl
  · exact clear _ (by omega)

theorem hit (x : Run) (b : Nat) : first (b+1) (push x true) = 0 :=
  found (by omega) (fun _ h => by omega) rfl

def Kept (r b : Nat) (x y : Run) := Before (span (r+b) b x) x y

theorem clear_step (r b : Nat) (x y : Run) :
    Kept r (b+1) (push x false) (push y false) ↔ Kept r b x y := by
  have h := (meaning b x).1
  have a : span (r+(b+1)) (b+1) (push x false) = span (r+b) b x + 1 := by
    unfold span wait
    rw [missed]
    omega
  rw [Kept,a,equal_bit,Kept]

theorem hit_step (r b : Nat) (x y : Run) :
    Kept r (b+1) (push x true) (push y true) ↔ Before (max b (r-1)) x y := by
  have a : span (r+(b+1)) (b+1) (push x true) = max b (r-1) + 1 := by
    unfold span wait
    rw [hit]
    omega
  rw [Kept,a,equal_bit]

theorem total (r b : Nat) : Price (Kept r b) (price r b) := by
  induction b with
  | zero =>
    rw [price]
    apply transfer _ (raw r)
    intro x y
    simp [Kept,span,wait]
  | succ b ih =>
    rw [price]
    refine join (clear_step r b) (hit_step r b) ?_ ih (raw _)
    intro x y h
    exact Bool.false_ne_true (h 0 (by unfold span; omega))

theorem all_clear (le : b ≤ n) :
    Price (Required n b (binary n)) (price (n-b) b) := by
  apply transfer _ (total (n-b) b)
  intro x y
  rw [length_rule le,Kept,Nat.sub_add_cancel le]

theorem optimum (n c : Nat) :
    Possible n (binary n) c ↔ ∃ b, b ≤ n ∧ price (n-b) b ≤ c := by
  rw [synthesis (uses n)]
  exact exists_congr fun b => and_congr_right (fun le => priced (all_clear le))

theorem narrow (small : b ≤ r) : price r b = 2^r + b * 2^(r-1) := by
  induction b with
  | zero => simp [price]
  | succ b ih =>
    rw [price,ih (by omega),Nat.max_eq_right (by omega),Nat.succ_mul,Nat.add_assoc]

theorem broad (big : r ≤ b) : price r b = 2^b + r * 2^(r-1) := by
  induction b with
  | zero => rw [show r = 0 by omega,narrow (by omega)]
  | succ b ih =>
    by_cases h : r ≤ b
    · rw [price,ih h,Nat.max_eq_left (by omega),Nat.pow_succ]; omega
    · rw [show r = b+1 by omega,narrow (by omega)]

def bill (r b : Nat) := 2^max b r + min b r * 2^(r-1)

theorem closed (r b : Nat) : price r b = bill r b := by
  unfold bill
  rcases Nat.le_total b r with h|h
  · rw [narrow h,Nat.max_eq_right h,Nat.min_eq_left h]
  · rw [broad h,Nat.max_eq_left h,Nat.min_eq_right h]

theorem frontier (n c : Nat) :
    Possible n (binary n) c ↔ ∃ b, b ≤ n ∧ bill (n-b) b ≤ c := by
  simp only [optimum,closed]

end Delegation.Renewal
