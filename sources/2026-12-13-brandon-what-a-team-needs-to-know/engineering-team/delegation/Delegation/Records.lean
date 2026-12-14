import Delegation.Poll

/-! A batch of size b costs at most 2^b−1 additional records. -/
namespace Delegation.First

variable {I : Type} (s : Staff I) (n : Nat)

def statuses (x : Run) : (g : List I) → Bits g.length
  | [] => ()
  | i::is => (red s n i x,statuses x is)

variable {s n} {x y : Run} {g : List I} {gs : List (List I)}

theorem each (h : statuses s n x g = statuses s n y g) :
    ∀ i, i ∈ g → red s n i x = red s n i y := by
  induction g with
  | nil => simp
  | cons a as ih =>
    rw [statuses,statuses] at h
    have eq := Prod.mk.inj h
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · exact eq.1
    · exact ih eq.2 i m

variable [DecidableEq I]

theorem yes_count {runs : List Run} (roster : g ⊆ s.people)
    (diff : runs.Pairwise (Different s (poll s n (g::gs)) (gs.length+1)))
    (fires : ∀ x, x ∈ runs → fired s n g x = true) :
    runs.length ≤ fee g.length := by
  have le : (ok::runs).length ≤ 2^g.length := by
    apply Bits.injection_bound (fun x => statuses s n x g)
    apply List.pairwise_cons.mpr
    constructor
    · intro y m e
      have a := (public (each e)).trans (fires y m)
      obtain ⟨i,_,h⟩ := List.any_eq_true.mp a
      rw [clean] at h
      contradiction
    · apply diff.imp_of_mem
      intro a b ma mb ne eq
      apply ne
      refine (split_record roster).mpr ⟨each eq,?_⟩
      simp only [reset,fires a ma,fires b mb,if_true]
      exact refl _ _ _ _
  rw [List.length_cons] at le
  unfold fee
  omega

theorem no_count {runs : List Run} {bound : Nat} (roster : g ⊆ s.people)
    (diff : runs.Pairwise (Different s (poll s n (g::gs)) (gs.length+1)))
    (quiet : ∀ x, x ∈ runs → fired s n g x = false)
    (lim : Limit s (poll s n gs) gs.length bound) : runs.length ≤ bound := by
  apply lim
  apply diff.imp_of_mem
  intro a b ma mb ne h
  apply ne
  apply (split_record roster).mpr
  constructor
  · intro i m
    have green (x : Run) (mx : x ∈ runs) : red s n i x = false := by
      have no := List.any_eq_false.mp (quiet _ mx) _ m
      exact Bool.eq_false_iff.mpr no
    exact (green a ma).trans (green b mb).symm
  · simpa [reset,quiet _ ma,quiet _ mb] using h

theorem policy_limit (n : Nat) (roster : gs.flatten ⊆ s.people) :
    Limit s (poll s n gs) gs.length (1 + records (gs.map List.length)) := by
  induction gs with
  | nil =>
    intro runs diff
    apply Counting.same_label ()
    apply diff.imp
    exact fun {_ _} ne _ => ne (fun _ lt => (Nat.not_lt_zero _ lt).elim)
  | cons g gs ih =>
    have a : g ⊆ s.people := fun _ m => roster (List.mem_append.mpr (.inl m))
    have b : gs.flatten ⊆ s.people := fun _ m => roster (List.mem_append.mpr (.inr m))
    intro runs diff
    let flag := fired s n g
    have y := yes_count a (diff.filter flag) (fun _ m => (List.mem_filter.mp m).2)
    have z := no_count a (diff.filter (fun x => !flag x)) (by
      intro x m
      simpa [flag] using (List.mem_filter.mp m).2) (ih b)
    have len := Counting.split_length flag runs
    change runs.length ≤ 1 + (fee g.length + records (gs.map List.length))
    omega

def arrange (is : List I) : List Nat → List (List I)
  | [] => []
  | k::ks => is.take k :: arrange (is.drop k) ks

omit [DecidableEq I] in
theorem arranged {is : List I} {bs : List Nat} (h : bs.sum = is.length) :
    (arrange is bs).flatten = is ∧ (arrange is bs).map List.length = bs := by
  induction bs generalizing is with
  | nil =>
    simp at h
    simp [List.length_eq_zero_iff.mp h.symm,arrange]
  | cons b bs ih =>
    rw [List.sum_cons] at h
    obtain ⟨l,r⟩ := ih (is := is.drop b) (by rw [List.length_drop]; omega)
    simp [arrange,l,r,Nat.min_eq_left (show b ≤ is.length by omega)]

def Can (s : Staff I) (n d c : Nat) :=
  ∃ (M : Type) (p : Protocol I M), Local s p d ∧ Verdict s p d n ∧ Limit s p d c

theorem cover_bound {is : List I} (h : Covers s n is) {d c : Nat}
    (hd : 0 < d) (room : minimum d is.length ≤ c) : Can s n d c := by
  let gs := arrange is (planSizes d is.length)
  obtain ⟨len,cnt,num⟩ := sizes (k := is.length) hd
  have a : gs.flatten = is := (arranged cnt).1
  have b : gs.map List.length = planSizes d is.length := (arranged cnt).2
  have size : gs.length = d := by rw [← len,← b,List.length_map]
  have h' : Covers s n gs.flatten := a.symm ▸ h
  refine ⟨Bool,poll s n gs,size ▸ lawful n h'.1,size ▸ correct h',?_⟩
  rw [← size]
  intro xs diff
  have x := policy_limit n h'.1 xs diff
  rw [b,num] at x
  exact Nat.le_trans x room

end Delegation.First
