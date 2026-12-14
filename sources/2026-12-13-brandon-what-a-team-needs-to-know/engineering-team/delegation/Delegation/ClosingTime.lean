import Delegation.DriftingChoice
import Delegation.Initialize

/-! The last required age can change a possible design into an
impossible one. The small concrete job below exhibits a separate
jump when the review must survive future edits. -/
namespace Delegation.DriftingChoice
open CommonDecision CommonFuture

variable (n : Nat)
theorem horizon_iff (d : Nat) :
    (∃ p, Legal (need n) (ban n) p ∧ ∀ x y o, read n () x o → read n () y o →
      ∀ es : List Unit, es.length ≤ d → p (es.foldl (tick n) x) = p (es.foldl (tick n) y)) ↔
    d ≤ n := by
  constructor
  · rintro ⟨p,legal,same⟩
    apply Classical.byContradiction
    intro big
    have force (i : Nat) (h : i ≤ n+2) : p (pos n i h) = true := by
      induction i with
      | zero => exact legal.1 _ rfl
      | succ i ih =>
        let es : List Unit := List.replicate i ()
        have a := same (pos n 0 (by omega)) (pos n 1 (by omega)) 0
          rfl rfl es (by simp [es]; omega)
        have f : es.foldl (tick n) (pos n 0 (by omega)) = pos n i (by omega) := by
          apply Fin.ext; rw [after]; simp [pos,es]; omega
        have g : es.foldl (tick n) (pos n 1 (by omega)) = pos n (i+1) h := by
          apply Fin.ext; rw [after]; simp [pos,es]; omega
        rw [f,g] at a
        exact a.symm.trans (ih (by omega))
    exact Bool.false_ne_true ((legal.2 (pos n (n+2) (by omega)) rfl).symm.trans
      (force (n+2) (by omega)))
  · intro le
    obtain ⟨p,a,b⟩ := shortHorizon n
    exact ⟨p,a,fun x y o r s es len => b x y o r s es (Nat.le_trans len le)⟩

end Delegation.DriftingChoice

namespace Delegation.ClosingTime
open Architecture

def work (live : Bool) (cap : Nat) : Work where
  title := "Surviving an interruption"
  events := if live then ["finish","interrupt"] else []
  states := [⟨"done",[true],if live then ["done","done"] else []⟩,
    ⟨"staged",[false,true],if live then ["done","lost"] else []⟩,
    ⟨"lost",[false],if live then ["lost","lost"] else []⟩]
  readers := ["display","helper"]
  sources := []
  failures := 0
  identified := false
  maxBits := cap
  perBit := 3
  artifacts := [⟨"receipt",2,["display","helper"],[],["1","0","0"]⟩,
    ⟨"history",4,["display","helper"],[],["2","1","0"]⟩]

def outcome (live : Bool) (cap : Nat) := (build (work live cap)).map Prod.fst

set_option maxHeartbeats 4000000 in
theorem results :
    outcome false 1 = some 5 ∧ outcome true 1 = none ∧ outcome true 2 = some 10 := by
  decide +kernel

theorem budgets (k : Nat) :
    (available (work false 1) k ↔ 5 ≤ k) ∧ ¬available (work true 1) k ∧
    (available (work true 2) k ↔ 10 ≤ k) := by
  have point (f : Bool) (m : Nat) :
      available (work f m) k ↔ ∃ n, outcome f m = some n ∧ n ≤ k := by
    rw [all_budgets _ ⟨0,by change 0 < 3; decide⟩ (by simp [work])]
    unfold outcome
    cases build (work f m) with
    | none => simp
    | some val => obtain ⟨n,p,d⟩ := val; simp
  simp [point,results.1,results.2.1,results.2.2]

end Delegation.ClosingTime
