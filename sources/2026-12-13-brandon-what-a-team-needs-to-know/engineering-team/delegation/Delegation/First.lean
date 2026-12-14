import Std

/-!
A journey is an ordered run of flags. True means blocked. A witness
at n means that none of the first n stages blocks. No distribution
or cross-flag independence assumption is needed. Every assignment
of Boolean flags is available as an input.
-/
namespace Delegation.First

abbrev Run := Nat → Bool

def Clear (x : Run) (k : Nat) := ∀ j, j < k → x j = false

def Is (n : Nat) (x : Run) (r : Nat) :=
  r ≤ n ∧ Clear x r ∧ (r < n → x r = true)

def first : Nat → Run → Nat
  | 0,_ => 0
  | n+1,x =>
    let r := first n x
    if r < n then r else if x n then n else n+1

variable {x y : Run} {n k j e : Nat}

theorem shorter (h : Clear x k) (le : j ≤ k) : Clear x j :=
  fun i lt => h i (Nat.lt_of_lt_of_le lt le)

theorem success (h : Clear x k) (ok : x k = false) : Clear x (k+1) := by
  intro i lt
  by_cases u : i = k
  · rwa [u]
  · exact h _ (by omega)

theorem meaning (n : Nat) (x : Run) : Is n x (first n x) := by
  induction n with
  | zero => simp [Is,first,Clear]
  | succ n ih =>
    obtain ⟨le,pre,last⟩ := ih
    rw [first]
    split
    · exact ⟨by omega,pre,fun _ => last (by omega)⟩
    · have eq : first n x = n := by omega
      rw [eq] at pre
      cases h : x n
      · exact ⟨by simp,success pre h,by simp⟩
      · exact ⟨by simp,pre,fun _ => h⟩

theorem unique (a : Is n x k) (b : Is n x e) : k = e := by
  obtain ⟨l,p,t⟩ := a
  obtain ⟨m,q,u⟩ := b
  rcases Nat.lt_trichotomy k e with h | h | h
  · exact (Bool.false_ne_true ((q k h).symm.trans (t (by omega)))).elim
  · exact h
  · exact (Bool.false_ne_true ((p e h).symm.trans (u (by omega)))).elim

theorem found (lt : k < n) (pre : Clear x k) (last : x k = true) :
    first n x = k :=
  unique (meaning n x) ⟨Nat.le_of_lt lt,pre,fun _ => last⟩

theorem none_iff : first n x = n ↔ Clear x n := by
  constructor
  · intro h
    exact shorter (meaning n x).2.1 (Nat.le_of_eq h.symm)
  · intro h
    exact unique (meaning n x) ⟨Nat.le_refl _,h,by simp⟩

theorem truncate (le : k ≤ n) (x : Run) : first k x = min (first n x) k := by
  obtain ⟨hi,pre,last⟩ := meaning n x
  by_cases h : first n x < k
  · rw [Nat.min_eq_left (by omega)]
    exact found h pre (last (by omega))
  · rw [Nat.min_eq_right (by omega)]
    exact none_iff.mpr (shorter pre (by omega))

theorem extend (le : k ≤ e) (same : first k x = first k y)
    (view : ∀ j, k ≤ j → j < e → x j = y j) : first e x = first e y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact same
  | succ d ih =>
    rw [← Nat.add_assoc,first,first.eq_2 y (k+d),
        ih (fun j l r => view j l (by omega)),view (k+d) (by omega) (by omega)]

def ok : Run := fun _ => false
def failAt (i : Nat) (x : Run) : Run := fun j => if j = i then true else x j

theorem all_ok (n : Nat) : first n ok = n := none_iff.mpr (fun _ _ => rfl)

theorem hidden (le : k ≤ j) (h : Clear x k) : Clear (failAt j x) k := by
  intro i lt
  simp [failAt,show i ≠ j by omega,h i lt]

theorem changed (lt : j < n) (h : Clear x j) : first n (failAt j x) = j :=
  found lt (hidden (Nat.le_refl _) h) (by simp [failAt])

end Delegation.First
