import Delegation.Spacing

/-!
Minimum supplemental bits to change from one policy family to another.
The old code is fixed. A sender with the original history chooses one
fixed-width message, and the receiver has that message and the old code.
-/
namespace Delegation.Retool
open Thresholds

def Upgrade (n : Nat) (K L : Keys) (b : Nat) :=
  ∃ (add : Bits n → Bits b) (read : Nat → Bits b → Nat),
    ∀ x, read (code n K x) (add x) = code n L x

/-- Once the source no longer distinguishes anything, the destination
must be encoded in full. Otherwise the most recent bit is already shared. -/
def width : Nat → Keys → Keys → Nat
  | 0,_,_ => 1
  | n+1,K,L =>
    if active (n+1) K then max (width n K L) (width n (lower K) (lower L))
    else capacity (n+1) L

def note : (n : Nat) → Keys → Keys → Bits n → Nat
  | 0,_,_,_ => 0
  | n+1,K,L,(b,x) =>
    if active (n+1) K then (if b then note n (lower K) (lower L) x else note n K L x)
    else code (n+1) L (b,x)

def restore : (n : Nat) → Keys → Keys → Bits n → Nat → Bits n
  | 0,_,_,_,_ => ()
  | n+1,K,L,(b,reference),i =>
    if active (n+1) K then
      if b then (true,restore n (lower K) (lower L) reference i)
      else (false,restore n K L reference i)
    else word (n+1) L i

theorem fits (n : Nat) (K L : Keys) (x : Bits n) : note n K L x < width n K L := by
  induction n generalizing K L with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨b,x⟩ := x
    rw [width,note]
    split
    · have := ih K L x
      have := ih (lower K) (lower L) x
      cases b <;> simp <;> omega
    · exact in_range _ _ _

theorem works {n : Nat} {K : Keys} (L : Keys) {x y : Bits n} (eq : SameFor n K x y) :
    SameFor n L (restore n K L y (note n K L x)) x := by
  induction n generalizing K L with
  | zero => exact fun _ _ _ _ _ _ => by simp [Rolling.retained]
  | succ n ih =>
    change Bool × Bits n at x y
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    rw [restore,note]
    split
    · rename_i on
      have same := head on eq
      subst b
      cases a
      · exact negative.mpr (ih L (negative.mp eq))
      · exact positive.mpr (ih (lower L) (positive.mp eq))
    · exact same_code.mp (all_labels _ _ (in_range _ _ _))

def read (n b : Nat) (K L : Keys) (v : Nat) (msg : Bits b) :=
  code n L (restore n K L (word n K v) (Bits.value b msg))

theorem possible {n b : Nat} {K L : Keys} (room : width n K L ≤ 2^b) :
    Upgrade n K L b := by
  refine ⟨fun x => Bits.code b (note n K L x),read n b K L,?_⟩
  intro x
  rw [read,Bits.value_code _ (Nat.lt_of_lt_of_le (fits _ _ _ _) room)]
  exact same_code.mpr (works L (same_code.mp (all_labels _ _ (in_range _ _ _)).symm))

def Family (n : Nat) (K L : Keys) (m : Nat) :=
  ∃ f : Fin m → Bits n, (∀ i j, SameFor n K (f i) (f j)) ∧
    ∀ i j, SameFor n L (f i) (f j) → i = j

theorem hard (n : Nat) (K L : Keys) : Family n K L (width n K L) := by
  induction n generalizing K L with
  | zero =>
    exact ⟨fun _ => (),fun _ _ _ _ _ _ _ _ => by simp [Rolling.retained],
      fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩
  | succ n ih =>
    rw [width]
    split
    · by_cases le : width n (lower K) (lower L) ≤ width n K L
      · rw [Nat.max_eq_left le]
        obtain ⟨f,common,distinct⟩ := ih K L
        exact ⟨fun i => (false,f i),fun i j => negative.mpr (common i j),
          fun i j same => distinct i j (negative.mp same)⟩
      · rw [Nat.max_eq_right (Nat.le_of_not_ge le)]
        obtain ⟨f,common,distinct⟩ := ih (lower K) (lower L)
        exact ⟨fun i => (true,f i),fun i j => positive.mpr (common i j),
          fun i j same => distinct i j (positive.mp same)⟩
    · rename_i off
      refine ⟨fun i => word (n+1) L i.val,fun _ _ => irrelevant off _ _,?_⟩
      intro i j same
      have h := same_code.mpr same
      rw [all_labels _ _ i.isLt,all_labels _ _ j.isLt] at h
      exact Fin.ext h

theorem necessary {n b : Nat} {K L : Keys} (ok : Upgrade n K L b) :
    width n K L ≤ 2^b := by
  obtain ⟨add,decoder,works⟩ := ok
  obtain ⟨f,old,diff⟩ := hard n K L
  have separated : (List.finRange (width n K L)).Pairwise (fun i j => add (f i) ≠ add (f j)) := by
    apply (Counting.distinct_fin _).imp
    intro i j ne same
    apply ne
    apply diff
    apply same_code.mp
    rw [← works,← works (f j),same,same_code.mpr (old i j)]
  have bound := Bits.injection_bound (fun i => add (f i)) separated
  rwa [List.length_finRange] at bound

theorem exact_price (n b : Nat) (K L : Keys) :
    Upgrade n K L b ↔ digits (width n K L) ≤ b := by
  rw [digits_iff]
  exact ⟨necessary,possible⟩

end Delegation.Retool
