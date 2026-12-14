import Delegation.Records

/-! Extract a concrete list of speakers plus the left edges of their segments. -/
namespace Delegation.First

variable {I : Type} (s : Staff I) (n : Nat)

def speaker (k e : Nat) :=
  s.people.find? (fun i => decide (spanEnd n k (s.view i) = e))

def turns (t : Nat) := speaker s n (through s n t) (through s n (t+1))

def chosen := (List.range (rounds s n)).filterMap (turns s n)

def starts := (List.range (rounds s n)).map (through s n)

theorem assigned {t : Nat} (h : t < rounds s n) : ∃ i, turns s n t = some i := by
  cases a : turns s n t with
  | some i => exact ⟨i,rfl⟩
  | none =>
    obtain ⟨i,m,e⟩ := best s n _ ((terminal s n).2.2 _ h)
    exact (List.find?_eq_none.mp a _ m (decide_eq_true e)).elim

theorem responsibility {t : Nat} {i : I} (h : turns s n t = some i) :
    i ∈ s.people ∧ Has (s.view i) (through s n t) (through s n (t+1)) := by
  refine ⟨List.mem_of_find?_eq_some h,?_⟩
  have val := List.find?_some h
  have eq : spanEnd n (through s n t) (s.view i) = through s n (t+1) := of_decide_eq_true val
  rw [← eq]
  exact span_covers _ _ _

theorem allocated {xs : List Nat} (h : ∀ j, j ∈ xs → j < rounds s n) :
    (xs.filterMap (turns s n)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨i,e⟩ := assigned s n (h a List.mem_cons_self)
    simp [e,ih (fun j m => h j (List.mem_cons_of_mem _ m))]

theorem headcount : (chosen s n).length = rounds s n := by
  unfold chosen
  rw [allocated s n (fun _ m => List.mem_range.mp m),List.length_range]

theorem split_at {j t : Nat} (a : j < through s n t) :
    ∃ k, k < t ∧ through s n k ≤ j ∧ j < through s n (k+1) := by
  induction t with
  | zero => exact (Nat.not_lt_zero _ a).elim
  | succ t ih =>
    by_cases h : j < through s n t
    · obtain ⟨k,l,m,r⟩ := ih h
      exact ⟨k,by omega,m,r⟩
    · exact ⟨t,by omega,Nat.le_of_not_gt h,a⟩

theorem coverage (see : Seen s n) : Covers s n (chosen s n) := by
  constructor
  · intro i m
    obtain ⟨_,_,h⟩ := List.mem_filterMap.mp m
    exact (responsibility _ _ h).1
  · intro j l
    have a : through s n (rounds s n) = n := by
      rcases compile s n with ok|bad
      · exact ok.1
      · obtain ⟨i,m,h⟩ := see _ bad.1
        simp [bad.2.1 _ m] at h
    obtain ⟨t,lt,lo,hi⟩ := split_at s n (t := rounds s n) (j := j) (by rwa [a])
    obtain ⟨i,h⟩ := assigned s n lt
    exact ⟨i,List.mem_filterMap.mpr ⟨t,List.mem_range.mpr lt,h⟩,
      (responsibility _ _ h).2 _ lo hi⟩

theorem earlier {t u : Nat} (lt : t < u) (le : u ≤ rounds s n) :
    through s n t < through s n u :=
  Nat.lt_of_lt_of_le ((terminal s n).2.2 _ (Nat.lt_of_lt_of_le lt le)) (more _ _ lt)

theorem distinct_starts : (starts s n).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.nodup_range (n := rounds s n)).imp_of_mem
  intro a b ma mb ne eq
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact (Nat.ne_of_lt (earlier s n h (Nat.le_of_lt (List.mem_range.mp mb)))) eq
  · exact (Nat.ne_of_lt (earlier s n h (Nat.le_of_lt (List.mem_range.mp ma)))) eq.symm

end Delegation.First
