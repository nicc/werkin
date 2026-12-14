import Delegation.Pairing

namespace Delegation.Window.Latency

theorem sum_right (xs : List Nat) (a : Nat) : (xs ++ [a]).sum = xs.sum + a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

theorem sum_invariant {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem mass (n : Nat) (s : Stage) : (bag n s).sum = total n s.duration := by
  unfold bag
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,sum_right,total,ih]

theorem mass_invariant {n : Nat} {s t : Stage} (p : (bag n s).Perm (bag n t)) :
    total n s.duration = total n t.duration := by
  rw [← mass,← mass]
  exact sum_invariant p

theorem overrun_count (n : Nat) (a b : Stage) :
    global n [a,b] = count n (fun i => decide (a.budget+b.budget < a.duration i + b.duration i)) := by
  apply count_congr; intro i _; simp [overrun]

theorem constant_decisions (n : Nat) (r : Row) (v : Bool)
    (all : count n r = if v then n else 0) :
    ∀ i, i < n → r i = v := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    have prev := count_le n r
    have step : count (n+1) r = count n r + bit (r n) := rfl
    have both : r n = v ∧ count n r = if v then n else 0 := by
      rw [step] at all
      cases v <;> cases e : r n <;> simp [e,bit] at all ⊢ <;> omega
    intro i h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|lt
    · exact both.1
    · exact ih both.2 i lt

/-- If any pairing of two fixed duration histograms meets the sum
deadline everywhere, every pairing meets it somewhere. Thus the
n-1 gap in histogram_gap with rest=0 is the largest possible. -/
theorem histogram_ceiling {n : Nat} (pos : 0 < n) {a b a' b' : Stage}
    (same : a.budget+b.budget = a'.budget+b'.budget)
    (pa : (bag n a).Perm (bag n a')) (pb : (bag n b).Perm (bag n b'))
    (ok : global n [a,b] = 0) : global n [a',b'] ≤ n-1 := by
  have upper := count_le n (overrun [a',b'])
  change global n [a',b'] ≤ n at upper
  apply Nat.le_of_not_lt
  intro large
  have all : global n [a',b'] = n := by omega
  rw [overrun_count] at all ok
  have low : total n (fun i => a.duration i + b.duration i) ≤
      total n (fun _ => a.budget + b.budget) := by
    apply total_mono
    intro i lt
    have := constant_decisions n _ false ok i lt
    exact Nat.le_of_not_lt (of_decide_eq_false this)
  have high : total n (fun _ => a'.budget + b'.budget + 1) ≤
      total n (fun i => a'.duration i + b'.duration i) := by
    apply total_mono
    intro i lt
    exact of_decide_eq_true (constant_decisions n _ true all i lt)
  rw [total_add,total_const,mass_invariant pa,mass_invariant pb,same] at low
  rw [total_const,total_add,Nat.mul_succ] at high
  omega

end Delegation.Window.Latency
