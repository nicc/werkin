import Delegation.Coarsening
import Delegation.Subset
import Delegation.Bits

/-!
How many different public records can a correct binary decision require?
A packing consists of test positions of which no agent sees two.
On inputs supported there, each agent's view is already reproduced
by zero failures or by a single failure.
-/
namespace Delegation.First

variable {I M : Type} {s : Staff I} {p : Protocol I M}
  {d t n : Nat} {x y z : Run} {xs ys : List Nat}

theorem refl (s : Staff I) (p : Protocol I M) (t : Nat) (x : Run) : Same s p t x x :=
  fun _ _ _ _ => rfl

theorem sym (h : Same s p t x y) : Same s p t y x :=
  fun r l i m => (h r l i m).symm

theorem chain (h : Same s p t x y) (g : Same s p t y z) : Same s p t x z :=
  fun r l i m => (h r l i m).trans (g r l i m)

theorem restrict (h : Same s p d x y) (le : t ≤ d) : Same s p t x y :=
  fun r l => h r (Nat.lt_of_lt_of_le l le)

def pattern (xs : List Nat) : Run := fun j => decide (j ∈ xs)

structure Packing (s : Staff I) (n : Nat) (xs : List Nat) : Prop where
  unique : xs.Nodup
  bound : ∀ j, j ∈ xs → j < n
  separate : ∀ i, i ∈ s.people → ∀ j, j ∈ xs → ∀ k, k ∈ xs →
    s.view i j = true → s.view i k = true → j = k

def Verdict (s : Staff I) (p : Protocol I M) (d n : Nat) :=
  ∀ x y, Same s p d x y → binary n x = binary n y

def Different (s : Staff I) (p : Protocol I M) (d : Nat) (x y : Run) := ¬ Same s p d x y

def Limit (s : Staff I) (p : Protocol I M) (d c : Nat) :=
  ∀ xs : List Run, xs.Pairwise (Different s p d) → xs.length ≤ c

theorem smaller (h : Packing s n xs) (f : Nat → Bool) : Packing s n (xs.filter f) where
  unique := List.filter_sublist.nodup h.unique
  bound j m := h.bound j (List.mem_filter.mp m).1
  separate i mi j mj k mk :=
    h.separate i mi j (List.mem_filter.mp mj).1 k (List.mem_filter.mp mk).1

theorem flip_found (v : Verdict s p d n) {j : Nat} (lt : j < n) :
    Different s p d (pattern [j]) ok := by
  intro h
  have a := v _ _ h
  have all : Clear (pattern [j]) n := by simpa [binary,all_ok,none_iff] using a
  have b := all j lt
  simp [pattern] at b

def Quiet (s : Staff I) (p : Protocol I M) (t : Nat) (xs : List Nat) :=
  ∀ j, j ∈ xs → Same s p t (pattern [j]) ok


theorem one_flag (h : Packing s n xs) {i : I} (mi : i ∈ s.people)
    {j : Nat} (m : j ∈ xs) (sees : s.view i j = true)
    (sub : ys ⊆ xs) :
    Sees (s.view i) (pattern ys) (if j ∈ ys then pattern [j] else ok) := by
  intro k v
  by_cases e : k = j
  · subst k
    split <;> simp_all only [pattern,decide_true,decide_false,List.mem_singleton,ok]
  · have gone : k ∉ ys := fun a => e (h.separate i mi k (sub a) j m v sees)
    split <;> simp [pattern,ok,e,gone]

theorem silence (loc : Local s p d) (pack : Packing s n xs)
    (quiet : Quiet s p t xs) (le : t ≤ d) (sub : ys ⊆ xs) :
    Same s p t (pattern ys) ok := by
  induction t with
  | zero => exact fun _ l => (Nat.not_lt_zero _ l).elim
  | succ t ih =>
    have prev := ih (fun j m => restrict (quiet j m) (Nat.le_succ _)) (by omega)
    intro r l i m
    by_cases e : r < t
    · exact prev _ e i m
    have eq : r = t := by omega
    subst r
    by_cases some : ∃ j, j ∈ ys ∧ s.view i j = true
    · obtain ⟨j,u,v⟩ := some
      have same := one_flag pack m (sub u) v sub
      rw [if_pos u] at same
      have was := quiet j (sub u)
      exact (loc _ le _ m _ _ same (chain prev (sym (restrict was (Nat.le_succ _))))).trans
        (was _ (Nat.lt_succ_self _) _ m)
    · refine loc _ le _ m _ _ ?_ prev
      intro j v
      have ne : j ∉ ys := fun h => some ⟨j,h,v⟩
      simp [pattern,ok,ne]

end Delegation.First
