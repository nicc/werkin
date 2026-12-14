import Delegation.Brief
import Delegation.Crew

/-!
Minimize a failing workload by deletion. Uses the same feasibility
oracle as synthesis. Minimality is by inclusion. Order can select a
different witness and minimum cardinality is not promised.
-/
namespace Delegation.Conflict

variable {W Q A : Type}

/-- The accumulator holds cases already known to be necessary. -/
def trim (can : List W → Bool) : List W → List W → List W
  | _, [] => []
  | fixed, w::ws =>
    if can (fixed ++ ws) then w :: trim can (fixed ++ [w]) ws
    else trim can fixed ws

def Downward (can : List W → Bool) :=
  ∀ {xs ys}, xs ⊆ ys → can ys = true → can xs = true

def Minimal (can : List W → Bool) (xs : List W) :=
  can xs = false ∧ ∀ ys, ys ⊆ xs → (∃ w, w ∈ xs ∧ w ∉ ys) → can ys = true

theorem trim_spec {can : List W → Bool} (down : Downward can) (fixed ws : List W)
    (lose : can (fixed++ws) = false) :
    let core := trim can fixed ws
    core.Sublist ws ∧ can (fixed++core) = false ∧
    ∀ ys, ys ⊆ fixed++core → (∃ w, w ∈ core ∧ w ∉ ys) → can ys = true := by
  induction ws generalizing fixed with
  | nil =>
    simp only [trim]
    exact ⟨List.Sublist.refl _,lose,fun _ _ ⟨_,bad,_⟩ => False.elim (List.not_mem_nil bad)⟩
  | cons w ws ih =>
    rw [trim]
    split
    · rename_i needed
      obtain ⟨sub,bad,essential⟩ := ih (fixed++[w]) (by simpa [List.append_assoc] using lose)
      simp only [List.append_assoc,List.singleton_append] at bad essential
      refine ⟨sub.cons₂ _,bad,?_⟩
      rintro ys incl ⟨u,mem,miss⟩
      rcases List.mem_cons.mp mem with rfl|rest
      · apply down _ needed
        intro x hx
        rcases List.mem_append.mp (incl hx) with prev|step
        · exact List.mem_append.mpr (.inl prev)
        rcases List.mem_cons.mp step with rfl|inside
        · contradiction
        · exact List.mem_append.mpr (.inr (sub.subset inside))
      · exact essential ys incl ⟨u,rest,miss⟩
    · rename_i remove
      obtain ⟨sub,bad,essential⟩ := ih fixed (Bool.eq_false_iff.mpr remove)
      exact ⟨sub.cons _,bad,essential⟩

def explain (can : List W → Bool) (ws : List W) :=
  if can ws then none else some (trim can [] ws)

theorem explains {can : List W → Bool} (down : Downward can) {ws out : List W}
    (h : explain can ws = some out) : out.Sublist ws ∧ Minimal can out := by
  unfold explain at h
  split at h
  · contradiction
  · rename_i lose
    have same := Option.some.inj h
    subst out
    exact trim_spec down [] ws (Bool.eq_false_iff.mpr lose)

theorem solved (can : List W → Bool) (ws : List W) :
    explain can ws = none ↔ can ws = true := by
  simp [explain]

open Acquire Planner

def possible (t : Task W Q A) (b : Nat) (ws : List W) :=
  (search (game t) b (ws,b)).isSome

theorem possible_iff {t : Task W Q A} (all : Full t) (b : Nat) (ws : List W) :
    possible t b ws = true ↔ ∃ p, Works t ws b p := by
  rw [← solvable_iff t all]
  unfold possible
  cases hit : search (game t) b (ws,b) with
  | none => simp [(failed_iff _ _ _).mp hit]
  | some p => exact ⟨fun _ => ⟨_,search_sound _ hit⟩,fun _ => rfl⟩

theorem downward {t : Task W Q A} (all : Full t) (b : Nat) : Downward (possible t b) := by
  intro xs ys sub ok
  rw [possible_iff all] at ok ⊢
  obtain ⟨p,hp⟩ := ok
  exact ⟨p,fun w hw => hp w (sub hw)⟩

theorem task_core {t : Task W Q A} (all : Full t) {b : Nat} {ws out : List W}
    (h : explain (possible t b) ws = some out) :
    out.Sublist ws ∧ (¬ ∃ p, Works t out b p) ∧
    ∀ ys, ys ⊆ out → (∃ w, w ∈ out ∧ w ∉ ys) → ∃ p, Works t ys b p := by
  obtain ⟨sub,no,small⟩ := explains (downward all _) h
  exact ⟨sub,fun ok => Bool.false_ne_true (no.symm.trans ((possible_iff all _ _).mpr ok)),
    fun ys incl miss => (possible_iff all _ _).mp (small ys incl miss)⟩

end Delegation.Conflict
