import Delegation.Bits
import Delegation.ReserveLimit

/-!
A one-bit route-preserving report has only two possible meanings,
interchanged by complementation. It can carry no verdict variation
within a fixed route. Requiring both facts changes the alphabet.
-/
namespace Delegation.Mux

variable {M Z : Type}

theorem distinguish {f : Case → Z} (preserve : ¬ Hides f) {x y : Case}
    (eq : f x = f y) : x.route = y.route := by
  cases l : x.route <;> cases r : y.route
  · rfl
  · exact (preserve ⟨x,y,l,r,eq⟩).elim
  · exact (preserve ⟨y,x,r,l,eq.symm⟩).elim
  · rfl

def probe (d v : Bool) : Case := ⟨d,v,v⟩

theorem same {f : Case → Bool} (preserve : ¬ Hides f) {x y : Case}
    (eq : x.route = y.route) : f x = f y := by
  let z := probe (!x.route) false
  have ne : x.route ≠ z.route := by simp [z,probe]
  have a : f x ≠ f z := fun h => ne (distinguish preserve h)
  have b : f y ≠ f z := fun h => ne (eq.trans (distinguish preserve h))
  cases x' : f x <;> cases y' : f y <;> cases z' : f z <;> simp_all

theorem forced_bit (f : Case → Bool) :
    (¬ Hides f) ↔ f = Case.route ∨ f = fun x => !x.route := by
  constructor
  · intro ok
    have ne : f (probe false false) ≠ f (probe true false) :=
      fun h => Bool.false_ne_true (distinguish ok h)
    have copy (x : Case) : f x = f (probe x.route false) := same ok rfl
    cases e : f (probe false false)
    · have r : f (probe true false) = true := by cases h : f (probe true false) <;> simp [e,h] at ne ⊢
      left
      funext x
      rw [copy x]
      cases x.route <;> assumption
    · have r : f (probe true false) = false := by cases h : f (probe true false) <;> simp [e,h] at ne ⊢
      right
      funext x
      rw [copy x]
      cases x.route <;> assumption
  · rintro (rfl|rfl) ⟨x,y,l,r,eq⟩ <;> simp [l,r] at eq

theorem two_facts {b : Nat} {a : Team M (Bits b)} {m : M}
    (ok : Safe a 1 m (fun _ => 1))
    (read : Bits b → Bool) (correct : ∀ w, read (a.send m w) = value w) : 2 ≤ b := by
  let both := fun u : Bits 2 => a.send m (probe u.1 u.2.1)
  have unique : (Bits.all 2).Pairwise (fun u v => both u ≠ both v) := by
    apply (Bits.distinct 2).imp
    intro u v ne eq
    have x := distinguish (must_tell a ok) eq
    have fact (w : Bits 2) : read (both w) = w.2.1 := by
      rw [show both w = _ from rfl,correct]
      simp [value,probe]
    have y := (fact u).symm.trans ((congrArg read eq).trans (fact v))
    exact ne (Prod.ext x (Prod.ext y (Subsingleton.elim (α := Unit) _ _)))
  have h := Bits.injection_bound both unique
  rw [Bits.size] at h
  exact Counting.two_reflect h

def full : Team Unit (Bits 2) := balance (fun w => (w.route,value w,())) Prod.fst

theorem achievable (n : Nat) : Safe full n () (fun _ => 1) ∧
    ∀ w, (full.send () w).2.1 = value w :=
  ⟨sufficient (z := fun w => (w.route,value w,())) (route := Prod.fst) (fun _ => rfl)
    n _ (fun _ => Nat.le_refl _),fun _ => rfl⟩

end Delegation.Mux
