import Delegation.RefreshPlan

/-!
One-off discovery and a continuously reproducible record have
unbounded separation, both as a ratio of record counts and as an
additive difference of fixed-width index sizes.
-/
namespace Delegation.Renewal
open First

theorem examples (c : Nat) :
    (Can (individuals 6) 6 2 c ↔ 15 ≤ c) ∧
    (Possible 6 (binary 6) c ↔ 20 ≤ c) ∧
    (Can (individuals 12) 12 2 c ↔ 127 ≤ c) ∧
    (Possible 12 (binary 12) c ↔ 208 ≤ c) ∧
    (Can (individuals 64) 64 2 c ↔ 8589934591 ≤ c) ∧
    (Possible 64 (binary 64) c ↔ 33285996544 ≤ c) :=
  ⟨singleton_law _ _ _ (by decide),solve _ _,singleton_law _ _ _ (by decide),solve _ _,
   singleton_law _ _ _ (by decide),solve _ _⟩

theorem splits : choose 6 0 = 3 ∧ choose 8 0 = 5 ∧ choose 12 0 = 7 ∧ choose 64 0 = 34 := by
  decide

theorem instant (m c : Nat) : Can (individuals (m+m)) (m+m) 2 c ↔ 2^(m+1)-1 ≤ c := by
  rw [singleton_law _ _ _ (by decide),First.minimum,
    show (m+m)/2 = m by omega,show (m+m)%2 = 0 by omega,fee,Nat.pow_succ]
  have p := Nat.two_pow_pos m
  omega

theorem expense {r b m t : Nat} (sum : r+b = m+m) (large : 2^(t+t+1)+t ≤ m) :
    2^(m+t) ≤ bill r b := by
  unfold bill
  by_cases edge : m+t ≤ max b r
  · exact Nat.le_trans (Counting.two_mono edge) (Nat.le_add_right _ _)
  have q := Nat.two_pow_pos (t+t+1)
  have left : 2^(t+t+1) ≤ min b r := by omega
  have right : 2^(m-t-1) ≤ 2^(r-1) := Counting.two_mono (by omega)
  have mid := Nat.mul_le_mul left right
  rw [← Nat.pow_add,show t+t+1+(m-t-1) = m+t by omega] at mid
  exact Nat.le_trans mid (Nat.le_add_left _ _)

theorem unbounded (t : Nat) :
    ∃ n k, Can (individuals n) n 2 (2^k) ∧ ¬ Possible n (binary n) (2^(k+t)) := by
  let m := 2^((t+2)+(t+2)+1)+(t+2)
  refine ⟨m+m,m+1,(instant m _).mpr (Nat.sub_le _ _),?_⟩
  intro h
  obtain ⟨b,le,cost⟩ := (frontier _ _).mp h
  have upper := Nat.le_trans (expense (t := t+2) (m := m) (Nat.sub_add_cancel le)
    (Nat.le_refl _)) cost
  have bad := Counting.two_reflect upper
  omega

theorem ratio (t : Nat) : ∃ n, 2^t * First.minimum 2 n < minimum n := by
  obtain ⟨n,k,ok,fail⟩ := unbounded t
  have small := (singleton_law _ _ _ (by decide : 0 < 2)).mp ok
  have big := Nat.lt_of_not_ge (mt (solve _ _).mpr fail)
  rw [Nat.add_comm,Nat.pow_add] at big
  exact ⟨n,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ small) big⟩

end Delegation.Renewal
