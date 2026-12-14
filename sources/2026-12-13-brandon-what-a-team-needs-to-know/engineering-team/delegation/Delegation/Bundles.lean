import Delegation.Sections

/-!
A component is blocked if any of its subchecks fails. Components have
disjoint sets of subchecks. A worker who sees only part of a component
contributes exactly as much public information about that component as a
worker who sees none of it, under the full-record disclosure condition.
-/
namespace Delegation.First

structure Parts where
  items : Nat → List Nat
  owner : Nat → Nat
  present : ∀ g, ∃ j, j ∈ items g
  right : ∀ g j, j ∈ items g → owner j = g

variable {I : Type} (s : Staff I) (b : Parts)

def bundle (x : Run) : Run := fun g => (b.items g).any x

def complete (v : Run) : Run := fun g => (b.items g).all v

def components : Staff I := ⟨s.people,fun i => complete b (s.view i)⟩

def represent (x : Run) : Run := fun j => x (b.owner j)

theorem section_ok (x : Run) : bundle b (represent b x) = x := by
  funext g
  rw [Bool.eq_iff_iff]
  unfold bundle
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j,m,h⟩
    simpa [represent,b.right g j m] using h
  · intro h
    obtain ⟨j,m⟩ := b.present g
    exact ⟨j,m,by simp [represent,b.right g j m,h]⟩

/-- In a partially visible component, put failures on hidden items only. -/
def conceal (v x : Run) : Run :=
  fun j => (complete b v (b.owner j) || !v j) && x (b.owner j)

theorem realize (v x : Run) : bundle b (conceal b v x) = x := by
  funext g
  rw [Bool.eq_iff_iff]
  unfold bundle
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j,m,h⟩
    have e := (Bool.and_eq_true _ _).mp h
    simpa [b.right g j m] using e.2
  · intro h
    cases u : complete b v g
    · obtain ⟨j,m,ne⟩ := List.all_eq_false.mp u
      exact ⟨j,m,by simp [conceal,b.right g j m,h,ne]⟩
    · obtain ⟨j,m⟩ := b.present g
      exact ⟨j,m,by simp [conceal,b.right g j m,h,u]⟩

theorem hidden_view {v x y : Run} (same : Sees (complete b v) x y) :
    Sees v (conceal b v x) (conceal b v y) := by
  intro j sees
  cases u : complete b v (b.owner j)
  · simp [conceal,sees,u]
  · simp [conceal,sees,u,same _ u]

theorem read_bundle {v x y : Run} (same : Sees v x y) :
    Sees (complete b v) (bundle b x) (bundle b y) := by
  intro g reads
  have known := List.all_eq_true.mp reads
  rw [Bool.eq_iff_iff]
  unfold bundle
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨j,m,h⟩
    exact ⟨j,m,(same _ (known j m)).symm.trans h⟩
  · rintro ⟨j,m,h⟩
    exact ⟨j,m,(same _ (known j m)).trans h⟩

def abstraction : Abstraction s (components s b) (bundle b) where
  roster := rfl
  lift := represent b
  onto := section_ok b
  sees := fun _ _ _ _ => read_bundle b
  coupling i _ x y h :=
    ⟨_,_,realize b (s.view i) x,realize b (s.view i) y,hidden_view b h⟩

theorem all_or_nothing {A : Type} (f : Run → A) (d : Nat) :
    CanTell s (f ∘ bundle b) d ↔ CanTell (components s b) f d :=
  remove_detail (abstraction s b) _ _

theorem stage_report (n d : Nat) :
    CanTell s (first n ∘ bundle b) d ↔ through (components s b) n d = n :=
  (all_or_nothing _ _ _ _).trans ((exact_first _ _ _).trans (decide_rounds _ _ _))

end Delegation.First
