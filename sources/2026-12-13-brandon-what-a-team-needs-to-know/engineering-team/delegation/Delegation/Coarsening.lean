import Delegation.Walk
import Delegation.Bundles
import Delegation.Striping

/-! A binary verdict is a function of the first failure report. When it
is also the only public distinction permitted, a feasible discussion
can become impossible at every deadline. -/
namespace Delegation.First

def oneGroup (n : Nat) (positive : 0 < n) : Parts where
  items
    | 0 => List.range n
    | k+1 => [n+k]
  owner j := if j < n then 0 else j-n+1
  present
    | 0 => ⟨0,List.mem_range.mpr positive⟩
    | k+1 => ⟨n+k,by simp⟩
  right g j h := by
    cases g with
    | zero => simp [List.mem_range.mp h]
    | succ k =>
      have e : j = n+k := List.mem_singleton.mp h
      rw [e]; split <;> omega

def binary (n : Nat) (x : Run) := first n x == n

theorem verdict (n : Nat) (pos : 0 < n) (x : Run) :
    binary n x = true ↔ first 1 (bundle (oneGroup n pos) x) = 1 := by
  rw [none_iff]
  change _ ↔ ∀ j, j < 1 → bundle (oneGroup n pos) x j = false
  simp [binary,none_iff,Clear,bundle,oneGroup,List.any_eq_false]

theorem diagonal (n : Nat) (pos : 0 < n) (x y : Run) :
    binary n x = binary n y ↔
      (first 1 ∘ bundle (oneGroup n pos)) x = (first 1 ∘ bundle (oneGroup n pos)) y := by
  rw [Bool.eq_iff_iff,verdict n pos,verdict n pos]
  simp only [Function.comp_apply]
  have l := (meaning 1 (bundle (oneGroup n pos) x)).1
  have r := (meaning 1 (bundle (oneGroup n pos) y)).1
  omega

variable {I A B : Type} (s : Staff I)

theorem identical {f : Run → A} {g : Run → B}
    (h : ∀ x y, f x = f y ↔ g x = g y) (d : Nat) :
    CanTell s f d ↔ CanTell s g d := by
  unfold CanTell Exact
  simp only [h]

theorem coarse (n : Nat) (pos : 0 < n) :
    (∃ d, CanTell s (binary n) d) ↔ ∃ i, i ∈ s.people ∧ Has (s.view i) 0 n := by
  have eq (d : Nat) := (identical s (diagonal n pos) d).trans
    ((all_or_nothing _ _ _ _).trans (exact_first _ _ _))
  simp only [eq,eventually]
  constructor
  · intro h
    obtain ⟨i,m,v⟩ := h 0 (by decide)
    exact ⟨i,m,fun j _ lt => List.all_eq_true.mp v j (List.mem_range.mpr lt)⟩
  · rintro ⟨i,m,v⟩ j lt
    have e : j = 0 := by omega
    subst j
    refine ⟨i,m,?_⟩
    change (List.range n).all (s.view i) = true
    exact List.all_eq_true.mpr (fun k h => v k (Nat.zero_le _) (List.mem_range.mp h))

theorem harder {s : Staff Nat} {n d : Nat} (pos : 0 < n) (works : Feasible s n d)
    (slow : ¬ Feasible s n 1) :
    CanTell s (first n) d ∧ ∀ t, ¬ CanTell s (binary n) t :=
  ⟨(exact_first _ _ _).mpr works,fun t h =>
    slow ((one _ _ pos).mpr ((coarse s n pos).mp ⟨t,h⟩))⟩

theorem two_or_never :
    CanTell (grouped 9 100) (first 1000) 2 ∧
    ∀ t, ¬ CanTell (grouped 9 100) (binary 1000) t :=
  harder (by decide) contrast.2.1 contrast.2.2

end Delegation.First
