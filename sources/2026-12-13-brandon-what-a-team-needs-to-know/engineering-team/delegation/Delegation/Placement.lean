import Delegation.Checkpoint
import Delegation.Balance

/-!
Splitting a dependency chain has a multiplicative benefit. Once
independent boundaries are in place, further cuts are less valuable.
At fixed block count, balanced sizes are exactly the global minimizers.
-/
namespace Delegation.Isolate
open Rounds

theorem plus_one (x : Nat) : work x + 1 = 2^x := by
  have := Nat.two_pow_pos x
  unfold work
  omega

theorem cut (a b : Nat) :
    work (a+b) = work a + work b + work a * work b := by
  have h := plus_one (a+b)
  rw [Nat.pow_add,← plus_one a,← plus_one b,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h
  omega

theorem benefit (a b cost : Nat) :
    work a + work b + cost < work (a+b) ↔ cost < work a * work b := by
  rw [cut]
  omega

theorem mono {a b : Nat} (le : a ≤ b) : work a ≤ work b := by
  have := Counting.two_mono le
  unfold work
  omega

/-- Added boundaries can shorten the distances to the nearest
neighbors on one or both sides. -/
theorem diminishing {a b x y : Nat} (l : a ≤ x) (r : b ≤ y) :
    work (a+b) - (work a + work b) ≤ work (x+y) - (work x + work y) := by
  have := Nat.mul_le_mul (mono l) (mono r)
  rw [cut,cut]
  omega

theorem high (m k : Nat) :
    work m + (m+k)*2^m ≤ work (m+k) + m*2^m ∧
    (work m + (m+k)*2^m = work (m+k) + m*2^m → k ≤ 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : work (m+k+1) = work (m+k) + 2^(m+k) := by
      have a := plus_one (m+k+1)
      have b := plus_one (m+k)
      rw [Nat.pow_succ] at a
      omega
    have more := Counting.two_mono (show m ≤ m+k by omega)
    rw [← Nat.add_assoc,step,Nat.succ_mul]
    refine ⟨by omega,?_⟩
    intro eq
    have powers : 2^(m+k) ≤ 2^m := by omega
    have := Counting.two_reflect powers
    omega

theorem support (m x : Nat) :
    work m + x*2^m ≤ work x + m*2^m ∧
    (work m + x*2^m = work x + m*2^m ↔ x = m ∨ x = m+1) := by
  by_cases h : m ≤ x
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have ⟨le,eq⟩ := high m k
    refine ⟨le,fun e => by have := eq e; omega,?_⟩
    intro same
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl
    · rfl
    · have a := plus_one (m+1)
      have b := plus_one m
      rw [Nat.pow_succ] at a
      rw [Nat.succ_mul]
      omega
  · have le := Nat.mul_le_mul_right (2^m) (show x+1 ≤ m by omega)
    rw [Nat.succ_mul] at le
    have := plus_one m
    omega

theorem linear_bound (ns : List Nat) (m : Nat) :
    ns.length * work m + ns.sum * 2^m ≤ load ns + ns.length * (m*2^m) ∧
    (ns.length * work m + ns.sum * 2^m = load ns + ns.length * (m*2^m) ↔
      ∀ i, i ∈ ns → i = m ∨ i = m+1) := by
  induction ns with
  | nil => simp [load]
  | cons x xs ih =>
    have ⟨le,e⟩ := support m x
    have sum : load (x::xs) = work x + load xs := by simp [load]
    rw [sum,List.length_cons,List.sum_cons,Nat.add_mul x,Nat.succ_mul,Nat.succ_mul,
      List.forall_mem_cons,← e,← ih.2]
    omega

theorem fixed_optimum {xs : List Nat} {k n : Nat} (pos : 0 < k)
    (len : xs.length = k) (tot : xs.sum = n) :
    load (balanced k n) ≤ load xs ∧
    (load xs = load (balanced k n) ↔ ∀ x, x ∈ xs → x = n/k ∨ x = n/k+1) := by
  have lower := linear_bound xs (n/k)
  have hit := (linear_bound (balanced k n) (n/k)).2.mpr (choices k n)
  rw [balanced_length _ pos,balanced_sum _ pos] at hit
  rw [len,tot] at lower
  rw [← lower.2]
  omega

end Delegation.Isolate
