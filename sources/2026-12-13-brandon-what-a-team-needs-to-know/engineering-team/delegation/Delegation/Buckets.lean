import Delegation.Balances

/-!
A finite report partitions the accounts. The largest part has at least
ceiling(k/c) members. Residue classes attain the bound. The reporter
may use arbitrary relabelings.
-/
namespace Delegation.Buckets
open Linear Load Pareto

variable {k c : Nat}
def width (k c : Nat) := (k-1)/c+1

theorem covers (pos : 0 < c) (k : Nat) : k ≤ width k c * c := by
  have h := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((k-1)/c))
  change k-1 < width k c * c at h
  omega

theorem narrow (pos : 0 < c) {q : Nat} (enough : k ≤ q*c) (live : 0 < k) :
    width k c ≤ q :=
  (Nat.div_lt_iff_lt_mul pos).mpr (by omega)

def cell (f : Fin k → Fin c) (z : Fin c) : Cost k :=
  fun i => if f i = z then 1 else 0

theorem size (f : Fin k → Fin c) (z : Fin c) :
    mass (cell f z) = ((List.finRange k).filter (fun i => f i == z)).length := by
  have h (xs : List (Fin k)) :
      total xs (cell f z) = (xs.filter (fun i => f i == z)).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change cell f z x + total xs _ = _
      by_cases e : f x = z <;> simp [List.filter_cons,cell,e,ih]
      all_goals omega
  exact h _

theorem partition (f : Fin k → Fin c) :
    total (List.finRange c) (fun z => mass (cell f z)) = k := by
  unfold mass cell
  rw [Sums.pair_sum]
  have eq (i : Fin k) : total (List.finRange c) (fun z => if f i = z then 1 else 0) = 1 :=
    Sums.spike (Counting.distinct_fin _) (Counting.all_fin (f i)) (fun _ => 1)
  simp only [eq]
  rw [Sums.constant,List.length_finRange,Nat.mul_one]

theorem heavy (f : Fin k → Fin c) (live : 0 < k) :
    ∃ i, width k c ≤ mass (cell f (f i)) := by
  apply Classical.byContradiction
  intro bad
  have light (z : Fin c) : mass (cell f z) ≤ (k-1)/c := by
    by_cases used : ∃ i, f i = z
    · obtain ⟨i,rfl⟩ := used
      exact Nat.le_of_not_gt (fun gt => bad ⟨i,gt⟩)
    · have eq : cell f z = Balances.zero k := by
        funext i
        exact if_neg (fun h => used ⟨_,h⟩)
      rw [eq,Balances.empty]
      exact Nat.zero_le _
  have all : total (List.finRange c) (fun z => mass (cell f z)) ≤
      total (List.finRange c) (fun _ => (k-1)/c) := mono (fun z _ => light z)
  rw [partition,Sums.constant,List.length_finRange,Nat.mul_comm] at all
  have := Nat.div_mul_le_self (k-1) c
  omega

def residue (k : Nat) (pos : 0 < c) (i : Fin k) : Fin c := ⟨i.val % c,Nat.mod_lt _ pos⟩

def number (pos : 0 < c) (i : Fin k) : Fin (width k c) :=
  ⟨i.val / c,(Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le i.isLt (covers pos k))⟩

theorem balanced (k : Nat) (pos : 0 < c) (z : Fin c) :
    mass (cell (residue k pos) z) ≤ width k c := by
  let xs := (List.finRange k).filter (fun i => residue k pos i == z)
  have distinct : xs.Nodup := List.Pairwise.filter _ (Counting.distinct_fin _)
  have ok : (xs.map (number pos)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro i j hi hj ne h
    have same := congrArg Fin.val h
    have rem := congrArg Fin.val
      ((beq_iff_eq.mp (List.mem_filter.mp hi).2).trans (beq_iff_eq.mp (List.mem_filter.mp hj).2).symm)
    change i.val % c = j.val % c at rem
    change i.val / c = j.val / c at same
    have a := Nat.mod_add_div i.val c
    rw [rem,same,Nat.mod_add_div] at a
    exact ne (Fin.ext a.symm)
  have h := Counting.pair_ne_bound ok
  rw [List.length_map] at h
  rw [size]; exact h

end Delegation.Buckets
