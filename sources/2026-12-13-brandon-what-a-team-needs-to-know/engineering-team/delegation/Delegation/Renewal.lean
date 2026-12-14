import Delegation.JoinedView
import Delegation.CountTable

/-!
A window has n individual owners, index 0 newest. Even if a stable
two-round discussion initially reveals a scattered subset, there
is another discussion with the same total information whose first
round reads exactly a prefix.
-/
namespace Delegation.Renewal
open Rehearsal First

def view (i : Fin n) (x : Run) := x i.val
def push (x : Run) (a : Bool) : Run
  | 0 => a
  | i+1 => x i

def Before (k : Nat) (x y : Run) := ∀ j, j < k → x j = y j

variable {n b d t k : Nat} {M : Type} {p : Talk Run (Fin n) M} {x y z : Run}

theorem chain (h : Before b x y) (e : Before b y z) : Before b x z :=
  fun i l => (h i l).trans (e i l)

theorem reverse (h : Before b x y) : Before b y x := fun i l => (h i l).symm

theorem owned (n : Nat) : Tracks push (view (n := n)) := by
  intro a j
  rcases j with ⟨_|k,h⟩
  · exact ⟨⟨0,h⟩,fun _ _ _ => rfl⟩
  · exact ⟨⟨k,by omega⟩,fun _ _ eq => eq⟩

theorem sees (h : Before b x y) (e : Bool) : Before (b+1) (push x e) (push y e) := by
  rintro (_|i) l
  · rfl
  · exact h i (by omega)

theorem one (loc : Rehearsal.Local view p d) (lt : t < d) (i : Fin n)
    (past : EqualThrough p t x y)
    (hit : ∃ u v, EqualThrough p t x u ∧ EqualThrough p t x v ∧ p t i u ≠ p t i v)
    (same : p t i x = p t i y) : x i = y i := by
  obtain ⟨u,v,l,r,ne⟩ := hit
  apply Classical.byContradiction
  intro diff
  have h (a : Run) (ha : EqualThrough p t x a) : p t i x = p t i a := by
    by_cases e : x i = a i
    · exact loc t lt i x a e ha
    · have v : y i = a i := by
        cases ax : x i <;> cases ay : y i <;> cases aa : a i <;> simp_all
      exact same.trans (loc t lt i y a v (fun s h j => (past s h j).symm.trans (ha s h j)))
  exact ne ((h u l).symm.trans (h v r))

theorem empty (p : Talk Run (Fin n) M) (x y : Run) : EqualThrough p 0 x y :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem visible (loc : Rehearsal.Local view p 2) (stable : Stable push p 1)
    (i : Fin n) (hit : ∃ u v, p 0 i u ≠ p 0 i v)
    (same : EqualThrough p 1 x y) : Before (i.val+1) x y := by
  have full {a b : Run} (h : EqualThrough p 1 a b) : a i = b i := by
    obtain ⟨u,v,ne⟩ := hit
    exact one loc (by decide : 0 < 2) i (empty _ _ _)
      ⟨u,v,empty _ _ _,empty _ _ _,ne⟩ (h 0 (by decide) i)
  have back (k : Nat) (le : k ≤ i.val) {a b : Run} (h : EqualThrough p 1 a b) :
      a (i.val-k) = b (i.val-k) := by
    induction k generalizing a b with
    | zero => exact full h
    | succ k ih =>
      have z := ih (by omega) (stable a b h false)
      rw [show i.val-k = i.val-(k+1)+1 by omega] at z
      exact z
  intro j l
  have a := back (i.val-j) (by omega) same
  rwa [show i.val-(i.val-j) = j by omega] at a

theorem first_form (loc : Rehearsal.Local view p 2) (stable : Stable push p 1) :
    ∃ b, b ≤ n ∧ ∀ x y, EqualThrough p 1 x y ↔ Before b x y := by
  have upto (k : Nat) (le : k ≤ n) :
      ∃ b, b ≤ k ∧ (∀ x y, EqualThrough p 1 x y → Before b x y) ∧
        ∀ x y, Before b x y → ∀ i : Fin n, i.val < k → p 0 i x = p 0 i y := by
    induction k with
    | zero => exact ⟨0,by omega,fun _ _ _ _ l => by omega,fun _ _ _ _ l => by omega⟩
    | succ k ih =>
      let i : Fin n := ⟨k,le⟩
      by_cases hit : ∃ u v, p 0 i u ≠ p 0 i v
      · exact ⟨k+1,Nat.le_refl _,fun _ _ => visible loc stable i hit,
          fun x y eq j m => loc 0 (by decide) j x y (eq _ m) (empty _ _ _)⟩
      obtain ⟨b,h,past,now⟩ := ih (by omega)
      refine ⟨b,by omega,past,?_⟩
      intro a z eq j m
      by_cases early : j.val < k
      · exact now a z eq j early
      rw [show j = i by apply Fin.ext; change j.val = k; omega]
      exact Classical.byContradiction (fun ne => hit ⟨a,z,ne⟩)
  obtain ⟨b,h,f,g⟩ := upto n (Nat.le_refl _)
  refine ⟨b,h,fun a z => ⟨f _ _,?_⟩⟩
  intro eq r l i
  rw [show r = 0 by omega]
  exact g _ _ eq i i.isLt

end Delegation.Renewal
