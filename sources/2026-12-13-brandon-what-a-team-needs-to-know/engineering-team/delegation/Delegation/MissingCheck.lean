import Delegation.Assurance

/-! An infeasible catalog has two incompatible cases and a set of
roots that hits every available distinction. Return that witness. -/
namespace Delegation.Contamination
variable (w : Work)

def allOn : Selection w := fun _ => true

theorem keep {d : Selection w} (h : Works w d) : Works w (allOn w) := by
  rw [required] at *
  intro x y ne ds le
  obtain ⟨i,clean,diff⟩ := h x y ne ds le
  refine ⟨i,clean,?_⟩
  intro eq
  apply diff
  simp only [read,allOn,if_true] at eq
  simp [read,eq]

def missing := (casesOf w).find? (fun s => !covers w (allOn w) s)

theorem failure (s : Obstacle w) (h : missing w = some s) :
    decision w s.1 ≠ decision w s.2.1 ∧ s.2.2.length ≤ quota w ∧
    (∀ i, value w s.1 i ≠ value w s.2.1 i → ∃ r, r ∈ s.2.2 ∧ uses w i r) := by
  rcases s with ⟨x,y,ds⟩
  obtain ⟨ne,inD⟩ := (listed w x y ds).mp (List.mem_of_find?_eq_some h)
  have no : ¬ covers w (allOn w) (x,y,ds) = true := by
    have v : (!covers w (allOn w) (x,y,ds)) = true := List.find?_some (p := fun a => !covers w (allOn w) a) h
    simpa using v
  refine ⟨ne,size inD,?_⟩
  intro i diff
  apply Classical.byContradiction
  intro none
  apply no
  exact (hit w _ _ _ _).mpr ⟨i,fun r m use => none ⟨r,m,use⟩,diff⟩

theorem complete : solve w = none ↔ ∃ s, missing w = some s := by
  have right : missing w = none ↔ Works w (allOn w) := by
    rw [← exact_test,missing,List.find?_eq_none,good,List.all_eq_true]
    simp
  rw [impossible]
  constructor
  · intro h
    cases e : missing w with
    | none => exact False.elim (h ⟨_,right.mp e⟩)
    | some s => exact ⟨_,rfl⟩
  · rintro ⟨s,m⟩ ⟨d,valid⟩
    have a := right.mpr (keep w valid)
    rw [m] at a
    contradiction

end Delegation.Contamination
