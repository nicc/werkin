import Delegation.Contamination

/-! Exact least-cost selection with shared patterns of fallibility. -/
namespace Delegation.Contamination

variable (w : Work)

theorem listed (x y : W w) (ds : List String) :
    (x,y,ds) ∈ casesOf w ↔ decision w x ≠ decision w y ∧ ds ∈ groups w.sources (quota w) := by
  constructor
  · intro m
    obtain ⟨u,_,h⟩ := List.mem_flatMap.mp m
    obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
    split at h
    · contradiction
    · rename_i ne
      obtain ⟨_,inD,eq⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl,rfl⟩ : u = x ∧ v = y ∧ _ = ds := by simpa using eq
      exact ⟨by simpa using ne,inD⟩
  · rintro ⟨ne,m⟩
    exact List.mem_flatMap.mpr ⟨x,Counting.all_fin _,List.mem_flatMap.mpr
      ⟨y,Counting.all_fin _,by simp [ne,m]⟩⟩

theorem exact_test (d : Selection w) : good w d = true ↔ Works w d := by
  rw [required,good,List.all_eq_true]
  constructor
  · intro h x y ne ds le
    obtain ⟨es,m,top⟩ := enough w.sources ds _ le
    obtain ⟨i,untouched,diff⟩ :=
      (hit w d x y es).mp (h _ ((listed w x y es).mpr ⟨ne,m⟩))
    exact ⟨i,fun r mr use => untouched r (top r mr use.1) use,diff⟩
  · rintro h ⟨x,y,ds⟩ m
    obtain ⟨ne,mem⟩ := (listed w x y ds).mp m
    exact (hit w d x y ds).mpr (h x y ne ds (size mem))

def price (d : Selection w) :=
  (((List.finRange _).filter d).map (fun i => (w.checks.get i).cost)).sum

def options : List (Selection w) :=
  Tables.enum [false,true] false (List.finRange _)

def feasible : List (Nat × Selection w) :=
  let steps := casesOf w
  ((options w).filter fun d => steps.all (covers w d)).map (fun d => (price w d,d))

theorem feasible_iff (v : Nat) (d : Selection w) :
    (v,d) ∈ feasible w ↔ Works w d ∧ price w d = v := by
  have all (e : Selection w) : e ∈ options w :=
    Tables.all_functions _ Counting.all_fin (fun a => by cases a <;> simp) e
  change (v,d) ∈ ((options w).filter (good w)).map _ ↔ _
  simp [all,exact_test]

def solve := Score.best (feasible w)

theorem optimum : Optimization.Exact
    (fun v d => Works w d ∧ price w d = v) (solve w) := by
  constructor
  · intro v d h
    exact (feasible_iff w _ _).mp (Score.best_spec h).1
  · intro v d h
    obtain ⟨⟨u,z⟩,ok,lo⟩ := Score.best_le ((feasible_iff w _ _).mpr h)
    exact ⟨_,_,ok,lo⟩

theorem cheaper {v : Nat} {d : Selection w} (h : solve w = some (v,d)) :
    Works w d ∧ price w d = v ∧ ∀ y, Works w y → v ≤ price w y := by
  obtain ⟨⟨good,eq⟩,bound⟩ := Optimization.least (optimum w) h
  exact ⟨good,eq,fun y ok => bound _ _ ⟨ok,rfl⟩⟩

theorem impossible : solve w = none ↔ ¬ ∃ d, Works w d := by
  rw [solve,show Score.best (feasible w) = solve w from rfl,Optimization.failure (optimum w)]
  simp

end Delegation.Contamination
