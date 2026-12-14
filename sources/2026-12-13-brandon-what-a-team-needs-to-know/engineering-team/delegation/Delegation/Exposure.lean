import Delegation.Discreet
import Delegation.Session

/-!
The next public frontier can be computed using only access masks.
A missing flag truncates the contiguous segment available to a speaker.
-/
namespace Delegation.First
open Session

variable {I : Type} {n k e : Nat}

def missing (k : Nat) (v : Run) : Run := fun j => decide (k ≤ j) && !v j

def spanEnd (n k : Nat) (v : Run) := first n (missing k v)

theorem miss {v : Run} {j : Nat} : missing k v j = true ↔ k ≤ j ∧ v j = false := by
  simp [missing]

theorem span_bound (n k : Nat) (v : Run) : spanEnd n k v ≤ n := (meaning _ _).1

theorem gap {v : Run} (h : spanEnd n k v < n) :
    k ≤ spanEnd n k v ∧ v (spanEnd n k v) = false :=
  miss.mp ((meaning n (missing k v)).2.2 h)

theorem span_covers (n k : Nat) (v : Run) : Has v k (spanEnd n k v) := by
  intro j l h
  have eq := (meaning n (missing k v)).2.1 _ h
  simpa [missing,l] using eq

theorem spans {v : Run} (l : e ≤ n) (vsees : Has v k e) :
    e ≤ spanEnd n k v := by
  by_cases u : spanEnd n k v < e
  · have a := gap (Nat.lt_of_lt_of_le u l)
    exact (Bool.false_ne_true (a.2.symm.trans (vsees _ a.1 u))).elim
  · omega

variable (s : Staff I) (n : Nat)

def reach (k : Nat) :=
  max k (peak (fun i => spanEnd n k (s.view i)) s.people)

def through : Nat → Nat
  | 0 => 0
  | t+1 => reach s n (through t)

theorem advance (k : Nat) : k ≤ reach s n k := Nat.le_max_left _ _

theorem dominates {i : I} (mem : i ∈ s.people) (k : Nat) :
    spanEnd n k (s.view i) ≤ reach s n k :=
  (peak_iff (fun i => spanEnd n k (s.view i)) s.people _).mp
    (Nat.le_max_right _ _) _ mem

theorem ceiling {k : Nat} (le : k ≤ n) : reach s n k ≤ n :=
  Nat.max_le.mpr ⟨le,(peak_iff _ _ _).mpr (fun _ _ => span_bound _ _ _)⟩

theorem within (t : Nat) : through s n t ≤ n := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => exact ceiling _ _ ih

theorem mono {j k : Nat} (le : j ≤ k) : reach s n j ≤ reach s n k := by
  refine Nat.max_le.mpr ⟨Nat.le_trans le (advance s n k),(peak_iff _ _ _).mpr ?_⟩
  intro i m
  refine Nat.le_trans (spans (span_bound _ _ _) ?_) (dominates s n m k)
  exact fun a lo hi => span_covers _ _ _ _ (Nat.le_trans le lo) hi

theorem best (k : Nat) (progress : k < reach s n k) :
    ∃ i, i ∈ s.people ∧ spanEnd n k (s.view i) = reach s n k := by
  have nonempty : s.people ≠ [] := by
    intro h
    simp [reach,h,peak] at progress
  obtain ⟨i,m,h⟩ := reaches (fun i => spanEnd n k (s.view i)) nonempty
  unfold reach at progress ⊢
  exact ⟨i,m,h.trans (Nat.max_eq_right (by omega)).symm⟩

theorem holes (k : Nat) (i : I) (mem : i ∈ s.people) (low : reach s n k < n) :
    ∃ j, k ≤ j ∧ j ≤ reach s n k ∧ s.view i j = false := by
  have h := dominates s n mem k
  have a := gap (Nat.lt_of_le_of_lt h low)
  exact ⟨_,a.1,h,a.2⟩

end Delegation.First
