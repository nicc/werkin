import Delegation.Recode
import Delegation.Bisection

/-!
Search the proved monotone frontier for the earliest safe switch.
-/
namespace Delegation.Grace
open Thresholds

theorem after_wait {n b t : Nat} {K L : Keys} (ok : Transfer n K L b t) {u : Nat}
    (le : t ≤ u) : Transfer n K L b u := by
  obtain ⟨send,read,works⟩ := ok
  exact ⟨send,read,fun x es enough => works x es (Nat.le_trans le enough)⟩

theorem expires (n b : Nat) (K L : Keys) : Transfer n K L b n := by
  rw [frontier,digits_iff,Nat.sub_self,Retool.width]
  exact Nat.one_le_two_pow

theorem first (n b : Nat) (K L : Keys) :
    ∃ w, w ≤ n ∧ ∀ t, Transfer n K L b t ↔ w ≤ t := by
  have aux : ∀ u, Transfer n K L b u →
      ∃ w, w ≤ u ∧ ∀ t, Transfer n K L b t ↔ w ≤ t := by
    intro u
    induction u with
    | zero =>
      intro ok
      exact ⟨0,by decide,fun _ => ⟨fun _ => Nat.zero_le _,after_wait ok⟩⟩
    | succ u ih =>
      intro ok
      by_cases sooner : Transfer n K L b u
      · obtain ⟨w,bound,spec⟩ := ih sooner
        exact ⟨w,by omega,spec⟩
      refine ⟨u+1,Nat.le_refl _,fun t => ⟨?_,after_wait ok⟩⟩
      intro early
      exact Nat.lt_of_not_ge (fun le => sooner (after_wait early le))
  exact aux n (expires n b K L)

def earliest (n : Nat) (ks ls : List Nat) (b : Nat) :=
  n - Bisection.lastTrue n (fun i => decide (i ≤ n ∧ bill n ks ls (n-i) ≤ b))

theorem earliest_iff {n : Nat} {ks : List Nat} (sorted : ordered n ks = true)
    (ls : List Nat) (b t : Nat) :
    Transfer n (listKeys ks) (listKeys ls) b t ↔ earliest n ks ls b ≤ t := by
  obtain ⟨w,le,ok⟩ := first n b (listKeys ks) (listKeys ls)
  have law : ∀ i, decide (i ≤ n ∧ bill n ks ls (n-i) ≤ b) = true ↔ i ≤ n-w := by
    intro i
    rw [decide_eq_true_eq,← delayed sorted,ok]; omega
  rw [ok,earliest,Bisection.last_true law (by omega)]
  omega

end Delegation.Grace
