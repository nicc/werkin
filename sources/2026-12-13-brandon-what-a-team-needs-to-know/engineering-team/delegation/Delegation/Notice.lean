import Delegation.Dropout

/-!
Repair the dropout problem with lead times. A cycle has n+1 slots.
Cleanup is due in slot r. At slot i ≤ r the sensor may or may not
deliver the true remaining lead time r-i. At least one of these r+1
notices must arrive in each cycle. No other message is sent.
-/
namespace Delegation.Notice
open Beacon

abbrev Wave := Nat → Option Nat

structure Device (M : Type) where
  act : M → Option Nat → Bool
  next : M → Option Nat → M

variable {M : Type} {n r m : Nat}

def Legal (r : Nat) (w : Wave) :=
  (∀ i, w i = none ∨ (i ≤ r ∧ w i = some (r-i))) ∧
  ∃ i, i ≤ r ∧ w i = some (r-i)

def run (a : Device M) (s : M) (w : Wave) : Nat → M
  | 0 => s
  | i+1 => a.next (run a s w i) (w i)

def Works (n r : Nat) (a : Device M) (s : M) :=
  ∀ w, Legal r w → ∀ i, i ≤ n → a.act (run a s w i) (w i) = decide (i = r)

def laps (n : Nat) (a : Device M) (s : M) (schedule : Nat → Wave) : Nat → M
  | 0 => s
  | j+1 => run a (laps n a s schedule j) (schedule j) (n+1)

def Always (n r : Nat) (a : Device M) (s : M) :=
  ∀ schedule, (∀ j, Legal r (schedule j)) → ∀ j i, i ≤ n →
    a.act (run a (laps n a s schedule j) (schedule j) i) (schedule j i) = decide (i = r)

theorem one_cycle {a : Device M} {s : M} (h : Always n r a s) : Works n r a s :=
  fun w valid i lo => h (fun _ => w) (fun _ => valid) 0 i lo

def single (r j : Nat) : Wave := fun i => if i = j then some (r-i) else none

theorem exactly_one {j : Nat} (lo : j ≤ r) : Legal r (single r j) := by
  constructor
  · intro i
    by_cases e : i = j
    · exact .inr ⟨by omega,by simp [single,e]⟩
    · exact .inl (by simp [single,e])
  · exact ⟨j,lo,by simp [single]⟩

def asReader (a : Device M) : Reader M :=
  ⟨fun x _ => a.act x none,fun x _ => a.next x none⟩

theorem quiet {w : Wave} (a : Device M) (s : M) (j i : Nat)
    (h : ∀ t, t < i → w (j+t) = none) :
    run a s w (j+i) = silent (asReader a) (run a s w j) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,run,h i (by omega),ih (fun t lt => h _ (by omega))]
    rfl

theorem wait_all {a : Device M} {s : M} (h : Works n r a s) (le : r ≤ n)
    (i : Nat) (lt : i < r) :
    a.act (silent (asReader a) s i) none = false := by
  have quietBefore (t : Nat) (l : t < r) : single r r (0+t) = none :=
    by simp [single,show t ≠ r by omega]
  have eq := quiet (w := single r r) a s 0 i (fun t hi => quietBefore _ (by omega))
  have ok := h _ (exactly_one (Nat.le_refl r)) (0+i) (by omega)
  rw [quietBefore i lt,eq,decide_eq_false (by omega)] at ok
  exact ok

theorem one_early {a : Device M} {s : M} (h : Works n r a s) (le : r ≤ n)
    (i : Nat) (lt : i < r) :
    a.act (silent (asReader a) (a.next s (some r)) i) none = decide (i+1=r) := by
  have quietAfter (t : Nat) : single r 0 (1+t) = none := by
    simp [single,show 1+t ≠ 0 by omega]
  have eq := quiet (w := single r 0) a s 1 i (fun t _ => quietAfter t)
  have ok := h _ (exactly_one (Nat.zero_le r)) (1+i) (by omega)
  rw [quietAfter,eq,Nat.add_comm 1 i] at ok
  exact ok

theorem differs {a : Device M} {s : M} (h : Works n r a s) (le : r ≤ n)
    {i j : Nat} (lt : i < j) (bound : j ≤ r) :
    (if i = r then s else silent (asReader a) (a.next s (some r)) i) ≠
    (if j = r then s else silent (asReader a) (a.next s (some r)) j) := by
  intro eq
  rw [if_neg (by omega : i ≠ r)] at eq
  by_cases last : j = r
  · rw [if_pos last] at eq
    let d := r-1-i
    have same (t : Nat) :
        silent (asReader a) (a.next s (some r)) (i+t) = silent (asReader a) s t := by
      induction t with
      | zero => exact eq
      | succ t ih => exact congrArg (fun m => a.next m none) ih
    have hit := one_early h le (i+d) (by unfold d; omega)
    rw [same,wait_all h le _ (by unfold d; omega),decide_eq_true (by unfold d; omega)] at hit
    contradiction
  · rw [if_neg last] at eq
    have hit := one_early h le (j+(r-1-j)) (by omega)
    rw [← same_future eq (r-1-j),one_early h le _ (by omega),
      decide_eq_false (by omega : i+(r-1-j)+1 ≠ r),decide_eq_true (by omega)] at hit
    contradiction

theorem bound {a : Device (Fin m)} {s : Fin m} (h : Always n r a s) (le : r ≤ n) :
    r+1 ≤ m := by
  let f := fun i : Fin (r+1) =>
    if i.val = r then s else silent (asReader a) (a.next s (some r)) i.val
  have clean : ((List.finRange (r+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (Counting.distinct_fin _).imp
    intro i j ne e
    by_cases lt : i.val < j.val
    · exact differs (one_cycle h) le lt (by omega) e
    · exact differs (one_cycle h) le (by omega : j.val < i.val) (by omega) e.symm
  have := Counting.pair_ne_bound clean
  rwa [List.length_map,List.length_finRange] at this

end Delegation.Notice
