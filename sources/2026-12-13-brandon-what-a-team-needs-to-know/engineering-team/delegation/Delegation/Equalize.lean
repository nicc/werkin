import Delegation.BranchCount
import Delegation.Balance

/-! Equal batch sizes minimize the number of distinct public records.
An integer supporting line gives the lower bound without any real analysis. -/
namespace Delegation.First

theorem supporting (q x : Nat) :
    fee q + 2^q*x ≤ fee x + 2^q*q := by
  rcases Nat.lt_or_ge x q with l|h
  · have a := Nat.mul_le_mul_left (2^q) l
    rw [Nat.mul_succ] at a
    have := Nat.two_pow_pos q
    unfold fee; omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simp
    | succ k ih =>
      have a := Counting.two_mono (Nat.le_add_right q k)
      have b := Nat.two_pow_pos (q+k)
      unfold fee at ih ⊢
      rw [← Nat.add_assoc,Nat.pow_succ,Nat.mul_succ]
      omega

theorem aggregate (q : Nat) (bs : List Nat) :
    bs.length * fee q + 2^q * bs.sum ≤ records bs + 2^q*(bs.length*q) := by
  induction bs with
  | nil => simp [records]
  | cons x xs ih =>
    rw [List.length_cons,List.sum_cons,Nat.succ_mul,Nat.succ_mul,
      Nat.mul_add,Nat.mul_add (2^q) (xs.length*q)]
    change _ ≤ (fee x + records xs) + _
    have := supporting q x
    omega

def mixSizes (d q r : Nat) := List.replicate r (q+1) ++ List.replicate (d-r) q

def planSizes (d k : Nat) := mixSizes d (k/d) (k%d)

def minimum (d k : Nat) := 1 + d * fee (k/d) + (k%d) * 2^(k/d)

theorem sizes {d k : Nat} (hd : 0 < d) :
    (planSizes d k).length = d ∧ (planSizes d k).sum = k ∧
      1+records (planSizes d k) = minimum d k := by
  let q := k / d
  let r := k % d
  have le : r ≤ d := Nat.le_of_lt (Nat.mod_lt _ hd)
  have div : r + d*q = k := Nat.mod_add_div _ _
  have eq : fee (q+1) = fee q + 2^q := by
    have := Nat.two_pow_pos q
    unfold fee
    rw [Nat.pow_succ]
    omega
  change (mixSizes d q r).length = d ∧ (mixSizes d q r).sum = k ∧
    1+records (mixSizes d q r) = 1 + d*fee q + r*2^q
  simp only [mixSizes,records,List.length_append,List.length_replicate,Rounds.sum_append,
    List.map_append,List.map_replicate,List.sum_replicate_nat,eq,Nat.mul_add,Nat.mul_one,
    Nat.sub_mul]
  have := Nat.mul_le_mul_right q le
  have := Nat.mul_le_mul_right (fee q) le
  omega

theorem optimum {k d : Nat} (bs : List Nat) (len : bs.length = d) (cnt : bs.sum = k) :
    minimum d k ≤ 1 + records bs := by
  have a := aggregate (k/d) bs
  rw [len,cnt] at a
  have split : 2^(k/d)*k = k%d*2^(k/d) + 2^(k/d)*(d*(k/d)) := by
    rw [Nat.mul_comm (k%d),← Nat.mul_add,Nat.mod_add_div]
  rw [split] at a
  unfold minimum
  omega

theorem packing_bound {I M : Type} {s : Staff I} {p : Protocol I M}
    {d n c : Nat} {xs : List Nat}
    (loc : Local s p d) (v : Verdict s p d n)
    (pack : Packing s n xs) (lim : Limit s p d c) : minimum d xs.length ≤ c := by
  obtain ⟨bs,h,g,l⟩ := lower loc v pack lim
  exact Nat.le_trans (optimum bs h g) l

end Delegation.First
