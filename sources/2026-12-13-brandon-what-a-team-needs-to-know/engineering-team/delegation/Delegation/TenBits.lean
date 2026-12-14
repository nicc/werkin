import Delegation.CountFixed

/-!
A concrete phase change. Ten bits can index every possible adaptive
record in a three-round decision. Even committing only the first two
batch sizes in advance costs at least 1,030 distinct records.
-/
namespace Delegation.Symmetric
open First Thresholds

theorem fan_bound {f g : Keys → Nat} (h : ∀ K, f K ≤ g K) (b : Nat) (K : Keys) :
    fan b K f ≤ fan b K g := by
  induction b generalizing K with
  | zero => exact h K
  | succ b ih => exact Nat.add_le_add (ih K) (ih (Thresholds.lower K))

theorem uniform (b : Nat) (K : Keys) {f : Keys → Nat} (h : ∀ J, f J = 1) :
    fan b K f = 2^b := by
  induction b generalizing K with
  | zero => exact h K
  | succ b ih => rw [fan,ih,ih,Nat.pow_succ]; omega

theorem one_round (m : Nat) (K : Keys) :
    cost 1 m K = if active m K then 2^m else 1 := by
  rw [(valid 0 _ _).2,last,offer,uniform _ _ (f := cost 0 _) (fun _ => rfl)]
  cases active m K <;> simp

theorem replace_large (m k : Nat) (K : Keys) :
    fixedCost [min k m] m K ≤ fixedCost [k] m K := by
  rcases Nat.le_total k m with a|b
  · rw [Nat.min_eq_left a]; exact Nat.le_refl _
  rw [Nat.min_eq_right b,fixedCost,fixedCost]
  split
  · rw [Nat.sub_eq_zero_of_le b,Nat.sub_self]
    have one (J : Keys) : fixedCost [] 0 J = 1 := by simp [fixedCost,one_round,active]
    rw [uniform _ _ one,uniform _ _ one]
    exact Counting.two_mono b
  · exact Nat.le_refl _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem schedule_table :
    ((List.range 13).all fun b => (List.range (13-b)).all fun k =>
      decide (1030 ≤ fixedCost [b,k] 12 (only 4))) = true := by decide

theorem fixed_minimum (b k : Nat) : 1030 ≤ fixedCost [b,k] 12 (only 4) := by
  by_cases le : b ≤ 12
  · have fact := List.all_eq_true.mp schedule_table b (List.mem_range.mpr (by omega))
    have lb : 1030 ≤ fixedCost [b,min k (12-b)] 12 (only 4) :=
      of_decide_eq_true (List.all_eq_true.mp fact (min k (12-b)) (List.mem_range.mpr (by omega)))
    refine Nat.le_trans lb ?_
    rw [fixedCost,fixedCost,if_pos (by decide : active 12 (only 4) = true),if_pos (by decide)]
    exact fan_bound (replace_large _ _) _ _
  · rw [fixedCost,if_pos (by decide),Nat.sub_eq_zero_of_le (by omega : 12 ≤ b)]
    have one (J : Keys) : fixedCost [k] 0 J = 1 := by simp [fixedCost,active]
    rw [uniform _ _ one]
    exact Nat.le_trans (by decide : 1030 ≤ 2^12) (Counting.two_mono (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem adaptive_value : Cache.result 12 (only 4) 3 = (8,958) := by decide

theorem adaptive_exact (c : Nat) :
    Within 12 (fun j => decide (4 ≤ j)) 3 c ↔ 958 ≤ c := by
  rw [Cache.right (threshold 4) _ _ (by decide),adaptive_value]

theorem gap {M : Type} {p : Protocol Nat M} {b k c : Nat}
    (loc : Local (individuals 12) p 3)
    (v : Computes p 12 3 (fun j => decide (4 ≤ j)))
    (cal : Calendar p 12 (fun x => decide (4 ≤ tally (List.range 12) x)) [b,k])
    (lim : Limit (individuals 12) p 3 c) : 1030 ≤ c :=
  Nat.le_trans (fixed_minimum b k) (precommitted (threshold 4) loc v cal lim)

theorem ten_bits :
    Within 12 (fun j => decide (4 ≤ j)) 3 (2^10) ∧
    ¬ ∃ (M : Type) (p : Protocol Nat M) (b k : Nat), Local (individuals 12) p 3 ∧
      Computes p 12 3 (fun j => decide (4 ≤ j)) ∧
      Calendar p 12 (fun x => decide (4 ≤ tally (List.range 12) x)) [b,k] ∧
      Limit (individuals 12) p 3 (2^10) := by
  refine ⟨(adaptive_exact _).mpr (by decide),?_⟩
  rintro ⟨_,_,_,_,loc,v,cal,lim⟩
  exact (by decide : ¬ 1030 ≤ 2^10) (gap loc v cal lim)

end Delegation.Symmetric
