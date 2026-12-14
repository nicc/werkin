import Delegation.Intervals

/-!
The intervals between consecutive observed cutoffs suffice. This
algorithm uses binomial counts within each such interval. It need not
enumerate windows, code words, or the full range of individual counts.
-/
namespace Delegation.Retool
open Thresholds

variable {n p r k : Nat} {ks ls : List Nat}

theorem empty (n : Nat) (L : Keys) : width n (listKeys []) L = capacity n L :=
  cold (by simp [active,listKeys]) _

theorem inside (L : Keys) (fits : p+r ≤ n) : capacity r (offset L p) ≤ capacity n L := by
  rw [← empty n L]
  exact from_gap L fits (fun _ _ _ => rfl)

theorem between (ok : ordered n (k::ks) = true) (L : Keys) :
    width n (listKeys (k::ks)) L =
      max (width (k-1) (listKeys ks) L) (capacity (n-k) (offset L k)) := by
  obtain ⟨pos,le,tail⟩ := ordered_cons.mp ok
  have above : Bare (listKeys (k::ks)) k (n-k) := by
    intro i big _
    simp [listKeys,Join,only,(top tail).2 i (by omega),show i ≠ k by omega]
  have below {p r : Nat} (bound : p+r ≤ k-1) :
      Bare (listKeys (k::ks)) p r ↔ Bare (listKeys ks) p r := by
    constructor
    · intro bare i lo hi
      simpa [listKeys,Join,only,show i ≠ k by omega] using bare i lo hi
    · intro bare i lo hi
      simp [listKeys,Join,only,bare i lo hi,show i ≠ k by omega]
  apply Nat.le_antisymm
  · obtain ⟨p,r,fits,bare,eq⟩ := witness_gap n (listKeys (k::ks)) L
    rw [eq]
    by_cases hi : k ≤ p
    · have shifted : offset L p = offset (offset L k) (p-k) := by
        funext i; simp only [offset]
        rw [show i+(p-k)+k = i+p by omega]
      rw [shifted]
      exact Nat.le_trans (inside _ (by omega : p-k+r ≤ n-k)) (Nat.le_max_right _ _)
    have limit : p+r ≤ k-1 := by
      by_cases across : k ≤ p+r
      · have h := bare k (by omega) across
        simp [listKeys,Join,only] at h
      omega
    exact Nat.le_trans (from_gap _ limit ((below limit).mp bare)) (Nat.le_max_left _ _)
  · apply Nat.max_le.mpr
    constructor
    · obtain ⟨p,r,limit,bare,eq⟩ := witness_gap (k-1) (listKeys ks) L
      rw [eq]
      exact from_gap _ (by omega : p+r ≤ n) ((below limit).mpr bare)
    · exact from_gap _ (by omega : k+(n-k) ≤ n) above

def segment (p r : Nat) : List Nat → List Nat
  | [] => []
  | k::ks =>
    if p < k ∧ k ≤ p+r then (k-p)::segment p r ks else segment p r ks

theorem segment_keys (p r : Nat) (xs : List Nat) (i : Nat) (lo : 0 < i) (hi : i ≤ r) :
    listKeys (segment p r xs) i = offset (listKeys xs) p i := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [segment]
    split
    · rename_i fits
      have eq : i = k-p ↔ i+p = k := by omega
      simp only [listKeys,Join,only,ih,offset,eq]
    · rename_i out
      simp [ih,offset,listKeys,Join,only,show i+p ≠ k by omega]

theorem segment_order (sorted : ordered n ks = true) (p r : Nat) :
    ordered r (segment p r ks) = true ∧ peak (segment p r ks) ≤ peak ks - p := by
  induction ks with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons k ks ih =>
    obtain ⟨lt,_,tail⟩ := ordered_cons.mp sorted
    obtain ⟨sorted',max'⟩ := ih tail
    rw [segment]
    split
    · rw [ordered_cons]
      exact ⟨⟨by omega,by omega,sorted'⟩,Nat.le_refl _⟩
    · exact ⟨sorted',show peak (segment p r ks) ≤ k-p by omega⟩

def price (targets : List Nat) : Nat → List Nat → Nat
  | n,[] => measure n (segment 0 n targets)
  | n,k::ks => max (price targets (k-1) ks) (measure (n-k) (segment k (n-k) targets))

theorem calculated {m : Nat} (old : ordered n ks = true) (new : ordered m ls = true) :
    price ls n ks = width n (listKeys ks) (listKeys ls) := by
  have eq (p r : Nat) :
      measure r (segment p r ls) = capacity r (offset (listKeys ls) p) :=
    (measured (segment_order new p r).1).trans (local_counts _ (segment_keys p r ls))
  induction ks generalizing n with
  | nil => rw [price,eq,at_zero,empty]
  | cons k ks ih =>
    obtain ⟨lt,_,tail⟩ := ordered_cons.mp old
    rw [price,between old,eq,ih (Gap.resize tail (by omega : peak ks ≤ k-1))]

theorem migration (old : ordered n ks = true) (new : ordered n ls = true) (b : Nat) :
    Upgrade n (listKeys ks) (listKeys ls) b ↔ digits (price ls n ks) ≤ b := by
  rw [calculated old new,exact_price]

end Delegation.Retool
