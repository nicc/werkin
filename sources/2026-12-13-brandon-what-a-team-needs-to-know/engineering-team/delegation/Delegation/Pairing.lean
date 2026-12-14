import Delegation.Latency

/-!
Even exact component histograms together with synchronized per-request
late bits can lose almost the whole answer for serial deadlines.
-/
namespace Delegation.Window.Latency

def bag (n : Nat) (s : Stage) := (List.range n).map s.duration

def first (k : Nat) : Stage :=
  ⟨k+1,fun i => if i ≤ k then 2*(k+1)-i else k+1⟩

def base (k : Nat) : Stage :=
  ⟨k+1,fun i => if i ≤ k then i else k+1⟩

def shifted (k : Nat) : Stage :=
  ⟨k+1,fun i => if i < k then i+1 else if i = k then 0 else k+1⟩

theorem same_bag (k rest : Nat) :
    (bag (k+1+rest) (shifted k)).Perm (bag (k+1+rest) (base k)) := by
  unfold bag
  induction rest with
  | zero =>
    have left : (List.range (k+1)).map (shifted k).duration =
        (List.range k).map Nat.succ ++ [0] := by
      rw [List.range_succ,List.map_append]
      have pre : (List.range k).map (shifted k).duration = (List.range k).map Nat.succ := by
        apply List.map_congr_left
        intro i hi
        simp [shifted,List.mem_range.mp hi]
      rw [pre]; simp [shifted]
    have right : (List.range (k+1)).map (base k).duration = List.range (k+1) := by
      apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
      intro i hi
      have := List.mem_range.mp hi
      simp [base,show i ≤ k by omega]
    rw [Nat.add_zero,left,right,List.range_succ_eq_map]
    exact List.perm_append_comm (l₂ := [0])
  | succ rest ih =>
    rw [Nat.add_succ,List.range_succ,List.map_append,List.map_append]
    have equal : (shifted k).duration (k+1+rest) = (base k).duration (k+1+rest) := by
      simp only [shifted,base]
      split <;> split <;> (try split) <;> omega
    simp only [List.map_singleton,equal]
    exact ih.append_right _

theorem same_flags (k : Nat) :
    late (first k) = (fun i => decide (i < k+1)) ∧
    late (base k) = (fun _ => false) ∧ late (shifted k) = (fun _ => false) := by
  refine ⟨?_,?_,?_⟩ <;> funext i
  · unfold late
    simp only [first]
    have iff : k+1 < (if i ≤ k then 2*(k+1)-i else k+1) ↔ i < k+1 := by split <;> omega
    simp only [iff]
  · simp only [late,base,decide_eq_false_iff_not]
    split <;> omega
  · simp only [late,shifted,decide_eq_false_iff_not]
    split <;> (try split) <;> omega

theorem total_old (k i : Nat) :
    (first k).duration i + (base k).duration i = 2*(k+1) := by
  simp only [first,base]
  split <;> omega

theorem total_new (k i : Nat) :
    2*(k+1) < (first k).duration i + (shifted k).duration i ↔ i < k := by
  simp only [first,shifted]
  split <;> split <;> (try split) <;> omega

theorem paired_flags (k : Nat) :
    overrun [first k,base k] = (fun _ => false) ∧
    overrun [first k,shifted k] = (fun i => decide (i < k)) := by
  have budgets : (first k).budget + (base k).budget = 2*(k+1) := by
    change k+1+(k+1) = _; omega
  have budgets' : (first k).budget + (shifted k).budget = 2*(k+1) := budgets
  constructor <;> funext i
  · simp [overrun,budgets,total_old]
  · simp only [overrun,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      budgets',total_new]

/-- Identical whole per-stage multisets of durations, identical late IDs,
same number of requests. A different matching flips k distinct decisions.
Increasing rest can make the local miss rate as small as desired. -/
theorem histogram_gap (k rest : Nat) :
    let n := k+1+rest
    (bag n (shifted k)).Perm (bag n (base k)) ∧
    [first k,base k].map late = [first k,shifted k].map late ∧
    observed n [first k,base k] = [k+1,0] ∧
    global n [first k,base k] = 0 ∧ global n [first k,shifted k] = k := by
  intro n
  obtain ⟨a,b,c⟩ := same_flags k
  have cnt : count n (fun _ => false) = 0 := by simp [count,bit,total_const]
  have lb : k+1 ≤ n := by unfold n; omega
  have old := (paired_flags k).1
  have fresh := (paired_flags k).2
  refine ⟨same_bag k rest,?_,?_,?_,?_⟩
  · simp [b,c]
  · simp only [observed,margins,List.map_cons,List.map_nil,a,b,cnt,
      count_prefix,Nat.min_eq_right lb]
  · rw [global,old,cnt]
  · rw [global,fresh,count_prefix,Nat.min_eq_right (by omega)]

theorem rare :
    (bag 10000 (shifted 99)).Perm (bag 10000 (base 99)) ∧
    [first 99,base 99].map late = [first 99,shifted 99].map late ∧
    observed 10000 [first 99,base 99] = [100,0] ∧
    global 10000 [first 99,base 99] = 0 ∧ global 10000 [first 99,shifted 99] = 99 :=
  histogram_gap 99 9900

end Delegation.Window.Latency
