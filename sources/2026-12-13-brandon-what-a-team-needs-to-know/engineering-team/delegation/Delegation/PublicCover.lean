import Delegation.Publicity
import Delegation.Diagnosis

/-! Search an arbitrary finite roster. A witness to the minimum cover
turns immediately into an optimal discussion at every positive deadline. -/
namespace Delegation.First
open Score

variable {I : Type} (s : Staff I) (n : Nat)

def coversTest (is : List I) :=
  (List.range n).all (fun j => is.any (fun i => s.view i j))

def candidates :=
  ((Experiment.subsets s.people).filter (coversTest s n)).map (fun xs => (xs.length,xs))

def smallest := Score.best (candidates s n)

variable {s n} {is : List I} {k : Nat}

theorem listed : (k,is) ∈ candidates s n ↔
    is ∈ Experiment.subsets s.people ∧ Covers s n is ∧ is.length = k := by
  constructor
  · intro m
    obtain ⟨ys,h,e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨u,v⟩ := List.mem_filter.mp h
    exact ⟨u,⟨(Subset.generated u).subset,
      fun j l => List.any_eq_true.mp (List.all_eq_true.mp v j (List.mem_range.mpr l))⟩,rfl⟩
  · rintro ⟨m,h,rfl⟩
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,List.all_eq_true.mpr
      (fun j l => List.any_eq_true.mpr (h.2 j (List.mem_range.mp l)))⟩,rfl⟩

theorem available (clean : s.people.Nodup) (h : Covers s n is) :
    ∃ ks, (ks.length,ks) ∈ candidates s n ∧ ks.length ≤ is.length := by
  classical
  let ks := s.people.filter (fun i => decide (i ∈ is))
  have both (i : I) : i ∈ ks ↔ i ∈ is :=
    ⟨fun m => of_decide_eq_true (List.mem_filter.mp m).2,
      fun m => List.mem_filter.mpr ⟨h.1 m,decide_eq_true m⟩⟩
  have sees : Covers s n ks := by
    refine ⟨List.filter_sublist.subset,?_⟩
    intro j l
    obtain ⟨i,m,v⟩ := h.2 j l
    exact ⟨i,(both _).mpr m,v⟩
  refine ⟨ks,listed.mpr ⟨Experiment.subset_list _ _,sees,rfl⟩,?_⟩
  apply Conflict.distinct_witness Eq (List.filter_sublist.nodup clean)
  exact fun i m => ⟨i,(both _).mp m,rfl,fun _ _ ne => ne⟩

def Least (s : Staff I) (n : Nat) (is : List I) :=
  Covers s n is ∧ ∀ js, Covers s n js → is.length ≤ js.length

theorem found_min (clean : s.people.Nodup) (hit : smallest s n = some (k,is)) :
    Least s n is ∧ is.length = k := by
  obtain ⟨m,le⟩ := best_spec hit
  obtain ⟨_,h,e⟩ := listed.mp m
  refine ⟨⟨h,?_⟩,e⟩
  intro js cv
  obtain ⟨ks,u,v⟩ := available clean cv
  rw [e]
  exact Nat.le_trans (le _ u) v

theorem synthesis (clean : s.people.Nodup) (hit : smallest s n = some (k,is))
    (d c : Nat) (pos : 0 < d) :
    Can s n d c ↔ minimum d k ≤ c := by
  obtain ⟨⟨cover,optimal⟩,e⟩ := found_min clean hit
  rw [cover_law cover optimal _ _ pos,e]

theorem absent (clean : s.people.Nodup) :
    smallest s n = none ↔ ¬ Seen s n := by
  constructor
  · intro h see
    obtain ⟨ks,u,_⟩ := available (s := s) (n := n) (is := s.people) clean ⟨fun _ m => m,see⟩
    rw [best_none.mp h] at u
    contradiction
  · intro unseen
    cases e : smallest s n with
    | none => rfl
    | some z =>
      have h := (found_min clean (k := z.1) (is := z.2) e).1.1
      apply False.elim
      apply unseen
      intro j l
      obtain ⟨i,m,v⟩ := h.2 j l
      exact ⟨i,h.1 m,v⟩

end Delegation.First
