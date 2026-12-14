import Delegation.Additional

/-!
A linear sweep over the sorted cutoffs, using binomial arithmetic.
It computes the exact number of states without constructing those states.
-/
namespace Delegation.Thresholds
open Memory

def listKeys : List Nat → Keys
  | [] => fun _ => false
  | k::ks => Join (listKeys ks) (only k)

def peak (ks : List Nat) := ks.headD 0

def ordered (n : Nat) : List Nat → Bool
  | [] => true
  | k::ks => decide (peak ks < k) && decide (k ≤ n) && ordered n ks

theorem ordered_cons {n k : Nat} {ks : List Nat} :
    ordered n (k::ks) = true ↔ peak ks < k ∧ k ≤ n ∧ ordered n ks = true := by
  simp [ordered,and_assoc]

theorem top {n : Nat} {ks : List Nat} (ok : ordered n ks = true) :
    Last (listKeys ks) (peak ks) := by
  induction ks with
  | nil => exact ⟨fun h => (Nat.lt_irrefl _ h).elim,fun _ _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨less,_,rest⟩ := ordered_cons.mp ok
    change Last (Join (listKeys ks) (only k)) k
    constructor
    · intro _; simp [Join,only]
    · intro i hi
      simp [Join,only,(ih rest).2 i (by omega),show i ≠ k by omega]

theorem symmetry (a b : Nat) : choose (a+b) a = choose (a+b) b := by
  induction a generalizing b with
  | zero => simp [choose,diagonal]
  | succ a ih =>
    induction b with
    | zero => rw [Nat.add_zero,diagonal,choose]
    | succ b inner =>
      have m := ih (b+1)
      rw [show a+1+b = a+(b+1) by omega] at inner
      rw [← Nat.add_assoc,show a+1+b = a+(b+1) by omega,
        choose.eq_3 (a+(b+1)) a,choose.eq_3 (a+(b+1)) b,m,inner,Nat.add_comm]

def count (n k : Nat) :=
  if n-k < k then fastChoose n (n-k) else fastChoose n k

theorem counts {n k : Nat} (le : k ≤ n) : count n k = choose n k := by
  unfold count
  split
  · rw [fastChoose_eq]
    have eq := symmetry (n-k) k
    rwa [Nat.sub_add_cancel le] at eq
  · rw [fastChoose_eq]

def measure (n : Nat) : List Nat → Nat
  | [] => 1
  | k::ks => measure n ks + count (n+1) k - count (n+1-k + peak ks) (peak ks)

theorem measured {n : Nat} {ks : List Nat} (sorted : ordered n ks = true) :
    measure n ks = capacity n (listKeys ks) := by
  induction ks with
  | nil =>
    have off : active n (listKeys []) = false := by simp [active,listKeys]
    exact (dormant off).symm
  | cons k ks ih =>
    obtain ⟨less,le,ok⟩ := ordered_cons.mp sorted
    have eq := additional n (top ok) less (by omega)
    rw [measure,ih ok,counts (show k ≤ n+1 by omega),
      counts (show peak ks ≤ n+1-k + peak ks by omega),listKeys,← eq,Nat.add_sub_cancel]

theorem exact_measure {n : Nat} {ks : List Nat} (sorted : ordered n ks = true) (b : Nat) :
    Fits (watch n (listKeys ks)) b ↔ measure n ks ≤ 2^b := by
  rw [exact_bits,measured sorted]

def all : Keys := fun _ => true

theorem every (n : Nat) : capacity n all = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have active : active (n+1) all = true := active_iff.mpr ⟨1,by decide,by omega,rfl⟩
    rw [capacity,if_pos active,show lower all = all by rfl,ih,Nat.pow_succ,Nat.mul_two]

theorem all_bits (n b : Nat) : Fits (watch n all) b ↔ n ≤ b := by
  rw [exact_bits,every]
  exact ⟨Counting.two_reflect,Counting.two_mono⟩

def cutoffs := [11,10,9,8,7,6,5,4,3,2,1]

theorem no_extra_bit :
    (¬ Rolling.Fits 10000 11 120 ∧ Rolling.Fits 10000 11 121) ∧
    (¬ Fits (watch 10000 (listKeys cutoffs)) 120 ∧ Fits (watch 10000 (listKeys cutoffs)) 121) ∧
    (¬ Fits (watch 10000 all) 9999 ∧ Fits (watch 10000 all) 10000) := by
  have sorted : ordered 10000 cutoffs = true := by decide
  refine ⟨Rolling.examples.2.1,?_,?_⟩
  · rw [exact_measure sorted,exact_measure sorted]
    decide
  · rw [all_bits,all_bits]
    decide

end Delegation.Thresholds
