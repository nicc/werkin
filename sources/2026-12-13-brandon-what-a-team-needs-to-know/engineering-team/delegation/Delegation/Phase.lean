import Delegation.Compaction

/-!
An arbitrarily large controller is necessary for a single job type
and two resource accounts. Extra storage slots cannot replace the
controller's memory when the outcome stream contains no clock.
-/
namespace Delegation.Compaction
open Dickson Energy

variable {M : Type} {n : Nat} {a : Machine M Bool} {x : State} {u : M}

/-- Follow the constant false outcome stream. Any winning controller
must handle this stream, even though all outcome streams are legal. -/
def brain (a : Machine M Bool) (u : M) : Nat → M
  | 0 => u
  | i+1 => a.next (brain a u i) false

def path (n : Nat) (a : Machine M Bool) (u : M) (x : State) : Nat → State
  | 0 => x
  | i+1 => step (game n) (path n a u x i) (a.action (brain a u i)) false

variable (ok : Keeps (game n) a u x)
include ok

theorem continues (i : Nat) : Keeps (game n) a (brain a u i) (path n a u x i) := by
  induction i with
  | zero => exact ok
  | succ i ih =>
    intro t
    exact ((ih (t+1)).2 false).2

theorem legal (i : Nat) :
    Can (game n) (path n a u x i) (a.action (brain a u i)) false :=
  (((continues ok i) 1).2 false).1

theorem constant (i : Nat) : total (path n a u x i) = total x := by
  induction i with
  | zero => rfl
  | succ i ih => exact (conserved (legal ok i)).trans ih

theorem bounded (i : Nat) : pending (path n a u x i) ≤ total x := by
  have eq := constant ok i
  unfold total at *
  omega

theorem tick (i : Nat) :
    pending (path n a u x (i+1)) + (if a.action (brain a u i) then n+1 else 0) =
    pending (path n a u x i) + 1 := by
  have h := (can _ _ _ _).mp (legal ok i)
  rw [path,(effect _ _ _ _).1]
  cases e : a.action (brain a u i) <;> simp [e] at * <;> omega

theorem repeat_gap {i j : Nat} (e : brain a u i = brain a u j) (r : Nat) :
    brain a u (i+r) = brain a u (j+r) ∧
    pending (path n a u x (i+r)) + pending (path n a u x j) =
      pending (path n a u x (j+r)) + pending (path n a u x i) := by
  induction r with
  | zero => exact ⟨e,Nat.add_comm _ _⟩
  | succ r ih =>
    have left := tick ok (i+r)
    have right := tick ok (j+r)
    rw [ih.1] at left
    refine ⟨congrArg (fun h => a.next h false) ih.1,?_⟩
    rw [← Nat.add_assoc,← Nat.add_assoc j]
    omega

omit ok in
theorem constant_gap {f : Nat → Nat} {i j limit : Nat} (bounded : ∀ h, f h ≤ limit)
    (lt : i < j) (gap : ∀ h, f (i+h) + f j = f (j+h) + f i) : f i = f j := by
  have many (r : Nat) :
      f i < f j → f i + r ≤ f (i+r*(j-i)) := by
    intro rising
    induction r with
    | zero => simp
    | succ r ih =>
      have := gap (r*(j-i))
      rw [Nat.succ_mul,show i+(r*(j-i)+(j-i)) = j+r*(j-i) by omega]
      omega
  have down (r : Nat) :
      f j < f i → f (i+r*(j-i)) + r ≤ f i := by
    intro falling
    induction r with
    | zero => simp
    | succ r ih =>
      have := gap (r*(j-i))
      rw [Nat.succ_mul,show i+(r*(j-i)+(j-i)) = j+r*(j-i) by omega]
      omega
  have := many (limit+1)
  have := down (limit+1)
  have := bounded (i+(limit+1)*(j-i))
  have := bounded i
  omega

theorem stock_equal {i j : Nat} (lt : i < j) (same : brain a u i = brain a u j) :
    pending (path n a u x i) = pending (path n a u x j) :=
  constant_gap (bounded ok) lt (fun h => (repeat_gap ok same h).2)

theorem span (i r : Nat) :
    pending (path n a u x (i+r)) = pending (path n a u x i)+r ∨
      pending (path n a u x (i+r))+n+1 ≤ pending (path n a u x i)+r := by
  induction r with
  | zero => exact .inl rfl
  | succ r ih =>
    have h := tick ok (i+r)
    rw [← Nat.add_assoc]
    split at h <;> omega

theorem distinct {i j : Nat} (lt : i < j) (short : j ≤ i+n) :
    brain a u i ≠ brain a u j := by
  intro eq
  have same := stock_equal ok lt eq
  have h := span ok i (j-i)
  rw [Nat.add_sub_cancel' (by omega : i ≤ j)] at h
  omega

omit ok

theorem size {m : Nat} {a : Machine (Fin m) Bool} {u : Fin m}
    (valid : Keeps (game n) a u x) : n+1 ≤ m := by
  let f := fun i : Fin (n+1) => brain a u i.val
  have nodup : ((List.finRange (n+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (Counting.distinct_fin _).imp
    intro i j ne same
    have eq : brain a u i.val = brain a u j.val := same
    rcases Nat.lt_or_ge i.val j.val with lt|le
    · exact distinct valid lt (by omega) eq
    · exact distinct valid (i := j.val) (j := i.val) (by omega) (by omega) eq.symm
  have := Counting.pair_ne_bound nodup
  rwa [List.length_map,List.length_finRange] at this

theorem exact_memory (n m : Nat) (x : State) :
    (∃ a : Machine (Fin m) Bool, ∃ i, Keeps (game n) a i x) ↔
      n ≤ total x ∧ n+1 ≤ m := by
  constructor
  · rintro ⟨a,i,valid⟩
    exact ⟨(enough _ _).mp ⟨_,_,_,valid⟩,size valid⟩
  · exact fun ⟨stock,states⟩ => realize stock states

end Delegation.Compaction
