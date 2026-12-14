import Delegation.Extraction
import Delegation.Records

/-!
The public prefix partitions inputs. Inside one cell of the partition
the next answer of actor i can only depend on its private view. Selected
answers can be extended arbitrarily outside that cell while preserving
their dependence on the selected private views.
-/
namespace Delegation.First
open Signed

variable {I M : Type} (s : Staff I) (p : Protocol I M)

def Joint (js : List I) (x y : Run) := ∀ i, i ∈ js → Sees (s.view i) x y
def Reads (js : List I) (g : Run → Bool) := ∀ x y, Joint s js x y → g x = g y

open Classical in
noncomputable def prefixCell (t : Nat) (a : Run) (xs : List Run) :=
  xs.filter fun x => decide (Same s p t a x)

open Classical in
noncomputable def saturate (js : List I) (xs : List Run) (f : Run → Bool) : Run → Bool :=
  fun x => decide (∃ y, y ∈ xs ∧ f y = true ∧ Joint s js x y)

variable {s p} {t d : Nat} {a x y z : Run} {xs : List Run} {js : List I}

theorem inside : x ∈ prefixCell s p t a xs ↔ x ∈ xs ∧ Same s p t a x := by
  simp [prefixCell]

theorem refine_cell [DecidableEq M] (s : Staff I) (p : Protocol I M)
    (t : Nat) (a : Run) (xs : List Run) :
    prefixCell s p (t+1) a xs =
      (prefixCell s p t a xs).filter ((channel (p t) s.people).same a) := by
  unfold prefixCell
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,Bool.and_eq_true,channel_eq]
  constructor
  · exact fun h => ⟨h t (Nat.lt_succ_self _),restrict h (Nat.le_succ _)⟩
  · rintro ⟨u,v⟩ j h
    by_cases l : j < t
    · exact v j l
    · rwa [show j = t by omega]

theorem along (l : Joint s js x y) (r : Joint s js x z) : Joint s js y z :=
  fun _ m _ v => (l _ m _ v).symm.trans (r _ m _ v)

theorem stable (s : Staff I) (js : List I) (xs : List Run) (f : Run → Bool) :
    Reads s js (saturate s js xs f) := by
  intro x y agree
  rw [Bool.eq_iff_iff]
  simp only [saturate,decide_eq_true_eq]
  constructor
  · rintro ⟨z,m,h,a⟩; exact ⟨z,m,h,along agree a⟩
  · rintro ⟨z,m,h,a⟩
    exact ⟨z,m,h,fun i u j v => (agree i u j v).trans (a i u j v)⟩

theorem extends_on {f : Run → Bool} (loc : Local s p d) (lt : t < d) (sub : js ⊆ s.people)
    (uses : Uses (p t) js f) (m : x ∈ prefixCell s p t a xs) :
    saturate s js (prefixCell s p t a xs) f x = f x := by
  rw [Bool.eq_iff_iff]
  simp only [saturate,decide_eq_true_eq]
  constructor
  · rintro ⟨y,n,h,a⟩
    have eq : Same s p t x y := chain (sym (inside.mp m).2) (inside.mp n).2
    exact (uses x y (fun i u => loc t lt i (sub u) x y (a i u) eq)).trans h
  · exact fun h => ⟨x,m,h,fun _ _ _ _ => rfl⟩

theorem pullback (loc : Local s p d) (lt : t < d) {w : Run → Int}
    (live : mass w (prefixCell s p (t+1) a xs) ≠ 0) :
    ∃ js : List I, js ⊆ s.people ∧ ∃ g : Run → Bool, Reads s js g ∧
      mass (mask w g) (prefixCell s p t a xs) ≠ 0 ∧
      ∃ ys : List Run, ys ⊆ prefixCell s p t a xs ∧
        ys.Pairwise (Different s p (t+1)) ∧ 2^js.length ≤ ys.length := by
  classical
  rw [refine_cell] at live
  obtain ⟨js,sub,f,uses,hit,ys,incl,dist,q⟩ := extract _ _ _ live
  let cell := prefixCell s p t a xs
  refine ⟨js,sub,saturate s js cell f,stable _ _ _ _,?_,ys,incl,?_,q⟩
  · rw [← Signed.restrict]
    have eq : cell.filter (saturate s js cell f) = cell.filter f :=
      List.filter_congr fun _ m => extends_on loc lt sub uses m
    rwa [eq]
  · apply dist.imp
    exact fun {_ _} ne h => ne (h t (Nat.lt_succ_self _))

end Delegation.First
