import Delegation.Decisive

/-!
The lower bound quantifies over all simultaneous deterministic two-round
public protocols, with arbitrary message alphabets. The upper bound is
attained by one-bit replies. Only n+1 canonical alternatives remain.
-/
namespace Delegation.Renewal
open Rehearsal First

variable {A M : Type} {n b c : Nat} {F : Run → A} {p : Talk Run (Fin n) M}

def Required (n b : Nat) (F : Run → A) := Future push (ask n b F) 2

def Good (p : Talk Run (Fin n) M) (F : Run → A) :=
  Rehearsal.Local view p 2 ∧ Answers p F ∧ Stable push p 2

theorem lower (h : Good p F) :
    ∃ b, b ≤ n ∧ ∀ x y, EqualThrough p 2 x y → Required n b F x y := by
  obtain ⟨loc,ok,st⟩ := h
  obtain ⟨N,q,qloc,qst,finer,equal⟩ := normalize (owned n) loc st
  obtain ⟨b,le,form⟩ := first_form qloc (qst 1)
  have solves : Answers q F := fun x y h => ok x y (finer x y h)
  have sub : Refines p (ask n b F) 2 := fun x y eq =>
    (record le).mpr (needs qloc solves form (equal x y eq))
  exact ⟨b,le,fun x y eq => (exact_record (owned n)).mp (cheapest (owned n) st sub x y eq)⟩

theorem upper (work : Uses n F) (le : b ≤ n) :
    ∃ q : Talk Run (Fin n) Bool, Good q F ∧
      ∀ x y, EqualThrough q 2 x y ↔ Required n b F x y := by
  obtain ⟨q,loc,eq⟩ := one_bit (owned n) (honest le F)
  have relation := eq 2 (by decide)
  refine ⟨q,⟨loc,?_,?_⟩,relation⟩
  · intro x y a
    exact decisive work ((record le).mp ((relation x y).mp a []))
  · intro x y a e
    exact (relation _ _).mpr fun es => (relation x y).mp a (e::es)

def Fits (R : Run → Run → Prop) (c : Nat) :=
  ∀ xs : List Run, xs.Pairwise (fun x y => ¬ R x y) → xs.length ≤ c

def Possible (n : Nat) (F : Run → A) (c : Nat) :=
  ∃ (M : Type) (p : Talk Run (Fin n) M), Good p F ∧ Fits (EqualThrough p 2) c

theorem cheaper {R T : Run → Run → Prop} (h : ∀ x y, R x y → T x y) (lim : Fits R c) :
    Fits T c := by
  intro xs ne
  exact lim xs (ne.imp (fun {x y} diff a => diff (h x y a)))

theorem synthesis (work : Uses n F) :
    Possible n F c ↔ ∃ b, b ≤ n ∧ Fits (Required n b F) c := by
  constructor
  · rintro ⟨_,_,h,lim⟩
    obtain ⟨b,le,g⟩ := lower h
    exact ⟨b,le,cheaper g lim⟩
  · rintro ⟨b,le,lim⟩
    obtain ⟨q,ok,eq⟩ := upper work le
    exact ⟨_,q,ok,cheaper (fun x y => (eq x y).mpr) lim⟩

end Delegation.Renewal
