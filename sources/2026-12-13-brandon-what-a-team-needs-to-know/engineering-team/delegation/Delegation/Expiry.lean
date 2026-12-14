import Delegation.TwoRounds

/-! The all-clear verdict. The first round sees b newest flags. Upon
the earliest arrival sequence that could clear this prefix, the
second round would need all remaining flags. Keep precisely that much. -/
namespace Delegation.Renewal
open Rehearsal First

variable {n b k : Nat} {x y : Run}

theorem any_clear : binary n x = true ↔ Clear x n := by simp [binary,none_iff]

theorem uses (n : Nat) : Uses n (binary n) := by
  intro x y eq
  apply Bool.eq_iff_iff.mpr
  rw [any_clear,any_clear]
  exact ⟨fun a i l => (eq _ l).symm.trans (a i l),fun a i l => (eq _ l).trans (a i l)⟩

theorem check (le : b ≤ n) : Reads n b (binary n) x y ↔
    Before b x y ∧ (Clear x b → Before n x y) := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    intro clear i l
    by_cases m : i < b
    · exact h i m
    apply g i l
    refine ⟨ok,failAt i ok,clear,?_,?_,?_⟩
    · intro j a
      simp [clear j a,failAt,show j ≠ i by omega,ok]
    · intro j a; simp [failAt,a]
    · intro eq
      have pos : Clear (failAt i ok) n := any_clear.mp
        (eq.symm.trans (by simp [binary,all_ok]))
      simpa [failAt] using pos i l
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    intro j l e
    apply g _ j l
    obtain ⟨u,v,l,r,_,ne⟩ := e
    apply Classical.byContradiction
    intro bad
    have zero (z : Run) (s : Before b x z) : binary n z = false :=
      Bool.eq_false_iff.mpr (fun a => bad fun i a' =>
        (s i a').trans (any_clear.mp a i (by omega)))
    exact ne ((zero u l).trans (zero v r).symm)

def wait (b : Nat) (x : Run) := b - first b x
def span (n b : Nat) (x : Run) := max b (n - wait b x)

theorem after (h : Before b x y) (es : List Bool) :
    Before (b+es.length) (es.foldl push x) (es.foldl push y) := by
  induction es generalizing b x y with
  | nil => exact h
  | cons e es ih =>
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih (sees h e)

theorem previous (es : List Bool) (x : Run) (j : Nat) :
    es.foldl push x (j+es.length) = x j := by
  induction es generalizing x j with
  | nil => rfl
  | cons e es ih =>
    rw [List.length_cons,List.foldl_cons,show j+(es.length+1) = (j+1)+es.length by omega]
    exact ih _ (j+1)

theorem soon (es : List Bool) (clear : Clear (es.foldl push x) b) : wait b x ≤ es.length := by
  unfold wait
  apply Classical.byContradiction
  intro lt
  have e := clear (first b x + es.length) (by omega)
  rw [previous,(meaning b x).2.2 (by omega)] at e
  contradiction

theorem earliest (x : Run) (b : Nat) :
    ∃ es : List Bool, es.length = wait b x ∧ Clear (es.foldl push x) b := by
  let t := wait b x
  refine ⟨List.replicate t false,List.length_replicate,?_⟩
  have h := (meaning b x).1
  have same : Before (first b x) x ok := (meaning b x).2.1
  have longer := after same (List.replicate t false)
  have idle (k : Nat) : (List.replicate k false).foldl push ok = ok := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have idle1 : push ok false = ok := by funext j; cases j <;> rfl
      rw [List.replicate_succ,List.foldl_cons,idle1,ih]
  rw [List.length_replicate,show first b x + t = b by unfold t wait; omega,idle] at longer
  exact longer

theorem length_rule (le : b ≤ n) :
    Required n b (binary n) x y ↔ Before (span n b x) x y := by
  constructor
  · intro h
    have pre := ((check le).mp ((record le).mp (h []))).1
    obtain ⟨es,len,clear⟩ := earliest x b
    have enough := ((check le).mp ((record le).mp (h es))).2 clear
    intro j l
    by_cases early : j < b
    · exact pre j early
    unfold span at l
    have eq := enough (j+es.length) (by omega)
    rwa [previous,previous] at eq
  · intro h es
    apply (record le).mpr
    apply (check le).mpr
    have later := after h es
    unfold span at later
    refine ⟨fun j l => later j (by omega),?_⟩
    intro clear j l
    have soonest := soon es clear
    exact later j (by omega)

end Delegation.Renewal
