import Delegation.SymmetricOutput

/-!
A symmetric output has precisely the future behavior classes of the
thresholds at which its value changes, even when disconnected ranges
share the same present output.
-/
namespace Delegation.Symmetric
open Rolling Memory Thresholds

variable {A : Type} {n : Nat} {f : Nat → A} {K : Keys} {x y : Bits n}

theorem coincidence (e : Changes f K) : Behavior n f x y ↔ SameFor n K x y := by
  induction n generalizing f K with
  | zero =>
    constructor
    · exact fun _ => irrelevant (by simp [active]) _ _
    · exact fun _ _ _ _ _ => by simp [retained]
  | succ n ih =>
    by_cases on : active (n+1) K = true
    · change Bool × Bits n at x y
      obtain ⟨a,x⟩ := x
      obtain ⟨b,y⟩ := y
      by_cases eq : a = b
      · subst b
        cases a
        · rw [delegates,negative]
          exact ih e
        · rw [delegates,positive]
          exact ih (raised e)
      · exact ⟨fun h => (eq (observe_head e on h)).elim,fun h => (eq (head on h)).elim⟩
    · refine ⟨fun _ => irrelevant on x y,?_⟩
      intro _ t ht u hu
      have := limit _ x t
      have := limit _ y t
      exact flat e on (by omega) (by omega)

theorem identical (e : Changes f K) :
    Equivalent (meter n f) x y ↔ Equivalent (watch n K) x y :=
  history.trans ((coincidence e).trans equivalent.symm)

def number (n : Nat) (e : Changes f K) : Numbering (meter n f) (capacity n K) :=
  ⟨code n K,word n K,in_range n K,fun _ => all_labels n K,
    fun _ _ => same_code.trans ((coincidence e).symm.trans history.symm)⟩

theorem states (e : Changes f K) (n c : Nat) :
    Size (meter n f) c ↔ capacity n K ≤ c := (number n e).states _

theorem bits (e : Changes f K) (n c : Nat) :
    Fits (meter n f) c ↔ capacity n K ≤ 2^c := (number n e).bits _

/-- Whatever canonical encoding one uses for the answer, its public
information can be upgraded to *all* adjacent changes without new bits. -/
theorem simultaneous {M : Type} (e : Changes f K) (write : Bits n → M) :
    Realizable (meter n f) write ↔ Realizable (watch n K) write := by
  let _ : Nonempty (Bits n) := ⟨fill n false⟩
  rw [possible_iff,possible_iff]
  simp only [identical e]

end Delegation.Symmetric
