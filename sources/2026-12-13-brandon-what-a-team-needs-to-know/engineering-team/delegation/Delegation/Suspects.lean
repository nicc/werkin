import Delegation.Elimination

/-! The exact number of queries from any residual hypothesis pool.
u is still unclassified, a and b are possible just under one label. -/
namespace Delegation.Elimination

def price (u a b : Nat) : Nat :=
  if u+a = 0 ∨ u+b = 0 then 0
  else if a+b = 0 ∧ u ≤ 2 then 1
  else u + u/2 + a + b - 1

def cost (p : Pool) := price p.both.length p.no.length p.yes.length

theorem zero (u a b : Nat) : price u a b = 0 ↔ u+a = 0 ∨ u+b = 0 := by
  unfold price
  split <;> simp_all
  split <;> omega

set_option maxHeartbeats 1500000 in
theorem hard (u a b i j k : Nat) (pu : i ≤ u) (pa : j ≤ a) (pb : k ≤ b) (size : i+j+k ≤ 2) :
    price u a b ≤ max (price (u-i) (i+a) (b-k)) (price (u-i) (a-j) (i+b)) + 1 := by
  unfold price
  split
  · omega
  split
  · omega
  all_goals (repeat' split) <;> omega

theorem lower {p : Pool} (clean : Clean p) (q : Test) :
    cost p ≤ max (cost (step p q false)) (cost (step p q true)) + 1 := by
  have h := hard _ _ _ _ _ _ (List.length_filter_le (hits q) p.both)
    (List.length_filter_le (hits q) p.no) (List.length_filter_le (hits q) p.yes) (at_most clean q)
  have same (xs : List Nat) :
      (missed q xs).length = xs.length - (xs.filter (hits q)).length := by
    have e := sum q xs
    unfold touched at e
    omega
  simpa only [cost,step,if_true,Bool.false_eq_true,if_false,List.length_append,same,touched] using h

def Ideal (u a b i j k : Nat) :=
  max (price (u-i) (i+a) (b-k)) (price (u-i) (a-j) (i+b)) < price u a b

theorem two (u a b : Nat) : Ideal (u+2) a b 2 0 0 := by
  unfold Ideal price
  (repeat' split) <;> omega

theorem lone (a : Nat) : Ideal 1 (a+1) 0 1 1 0 := by
  unfold Ideal price
  (repeat' split) <;> omega

theorem one (b : Nat) : Ideal 1 0 (b+1) 1 0 1 := by
  unfold Ideal price
  (repeat' split) <;> omega

theorem mix (u a b : Nat) : Ideal u (a+1) (b+1) 0 1 1 := by
  unfold Ideal price
  (repeat' split) <;> omega

theorem last : Ideal 1 0 0 1 0 0 := by unfold Ideal; decide

end Delegation.Elimination
