import Delegation.Experiment

/-!
Synthesis of shortest worst-case runbooks. Failure is relative to a
deadline. A closed losing family certifies failure for all deadlines.
-/
namespace Delegation.Experiment
open Planner

variable {W Q A : Type} (t : Task W Q A)

def solve (ws : List W) (d : Nat) : Option (Nat × Plan Q A) :=
  match Score.solve (game t) (clock t) d ws with
  | none => none
  | some z => if z.1 ≤ d then some z else none

theorem finish {ws : List W} {d : Nat} {p : Plan Q A} {v : Nat}
    (hit : solve t ws d = some (v,p)) :
    v ≤ d ∧ Valid (game t) ws p ∧ span t p = v ∧ Sure t ws v p := by
  unfold solve at hit
  cases out : Score.solve (game t) (clock t) d ws with
  | none => simp [out] at hit
  | some z =>
    rw [out] at hit
    change (if z.1 ≤ d then some z else none) = some (v,p) at hit
    split at hit
    · rename_i le
      have eq := Option.some.inj hit
      subst z
      have ⟨⟨valid,_⟩,value⟩ := Score.valid_result _ _ out
      rw [charged] at value
      exact ⟨le,valid,value,sound t valid (Nat.le_of_eq value)⟩
    · contradiction

theorem improves (all : Full t) {ws : List W} {d b : Nat} (le : b ≤ d)
    (yes : Possible t ws b) : ∃ v p, solve t ws d = some (v,p) ∧ v ≤ b := by
  obtain ⟨p,valid,spanLe⟩ := (exact_reduction t all ws b).mp yes
  have heightBound := Nat.le_trans (height_le t p) (Nat.le_trans spanLe le)
  obtain ⟨⟨v,r⟩,got,small⟩ := Score.dominates (game t) (clock t) (n := d)
    (p := p) (s := ws) ⟨valid,heightBound⟩
  rw [charged] at small
  have vb : v ≤ b := Nat.le_trans small spanLe
  exact ⟨v,r,by simp [solve,got,Nat.le_trans vb le],vb⟩

/-- Absolute minimum over finite runbooks. Even an alternative allowed
to have more syntactic nodes than the horizon cannot run faster. -/
theorem optimal (all : Full t) {ws : List W} {d v : Nat} {p : Plan Q A}
    (hit : solve t ws d = some (v,p)) :
    v ≤ d ∧ Sure t ws v p ∧ ∀ b, Possible t ws b → v ≤ b := by
  have ⟨upper,_,_,win⟩ := finish t hit
  refine ⟨upper,win,?_⟩
  intro b alternative
  by_cases within : b ≤ d
  · obtain ⟨r,q,also,le⟩ := improves t all within alternative
    rw [hit] at also
    exact (Prod.mk.inj (Option.some.inj also)).1.symm ▸ le
  · omega

theorem fails (all : Full t) (ws : List W) (d : Nat) :
    solve t ws d = none ↔ ¬ Possible t ws d := by
  constructor
  · intro miss yes
    obtain ⟨v,p,hit,_⟩ := improves t all (Nat.le_refl d) yes
    rw [miss] at hit
    contradiction
  · intro no
    cases hit : solve t ws d with
    | none => rfl
    | some pair =>
      obtain ⟨v,p⟩ := pair
      have ⟨le,valid,same,_⟩ := finish t hit
      exact (no ⟨p,sound t valid (by omega)⟩).elim

/-- Removing possible states cannot hurt. A refinement that prunes
outcomes must also keep every formerly available step live. -/
theorem reduced (t' : Task W Q A)
    (stop : ∀ w a, t.ok w a = true → t'.ok w a = true)
    (keep : ∀ q w, live t q w = true → live t' q w = true)
    (less : ∀ q w b, t'.after q w b ⊆ t.after q w b)
    (faster : ∀ q, fee t' q ≤ fee t q)
    {ws ys : List W} (small : ys ⊆ ws) {b d : Nat} (more : b ≤ d)
    {p : Plan Q A} (ok : Sure t ws b p) : Sure t' ys d p := by
  induction p generalizing ws ys b d with
  | stop a => exact fun x h => stop _ _ (ok _ (small h))
  | ask q l r il ir =>
    intro x hx
    obtain ⟨legal,le,left,right⟩ := ok x (small hx)
    have price := faster q
    exact ⟨keep q x legal,by omega,
      il (less q x false) (by omega) left,
      ir (less q x true) (by omega) right⟩

/-- The public candidates may enter a closed family where every possible
move is vulnerable to a continuation in the same family. -/
structure Trap (P : List W → Prop) : Prop where
  dead : ∀ ws, P ws → ∀ a, a ∉ (game t).terminal ws
  step : ∀ ws, P ws → ∀ q, q ∈ (game t).moves ws → ∃ b, P (update t ws q b)

theorem trapped {P : List W → Prop} (trap : Trap t P) {ws : List W} (stuck : P ws)
    (p : Plan Q A) : ¬ Valid (game t) ws p := by
  induction p generalizing ws with
  | stop a => exact trap.dead ws stuck _
  | ask q l r il ir =>
    rintro ⟨legal,left,right⟩
    obtain ⟨b,fail⟩ := trap.step ws stuck q legal
    cases b
    · exact il fail left
    · exact ir fail right

theorem impossible (all : Full t) {P : List W → Prop} (trap : Trap t P)
    {ws : List W} (stuck : P ws) (d : Nat) : ¬ Possible t ws d := by
  intro win
  obtain ⟨p,valid,_⟩ := (exact_reduction t all _ _).mp win
  exact trapped t trap stuck p valid

/-- Every impossibility of eventual finite termination admits a trap.
This existence statement does not assume a finite space of worlds. -/
theorem trap_iff (all : Full t) (ws : List W) :
    (∀ d, ¬ Possible t ws d) ↔ ∃ P, Trap t P ∧ P ws := by
  classical
  refine ⟨?_,fun ⟨_,trap,stuck⟩ => impossible t all trap stuck⟩
  intro no
  let P := fun xs => ∀ p, ¬ Valid (game t) xs p
  refine ⟨P,⟨fun xs h a => h (.stop a),?_⟩,?_⟩
  · intro xs h q legal
    by_cases left : P (update t xs q false)
    · exact ⟨false,left⟩
    refine ⟨true,?_⟩
    intro r vr
    apply left
    intro l vl
    exact h (.ask q l r) ⟨legal,vl,vr⟩
  · intro p hp
    exact no (span t p) ⟨p,sound t hp (Nat.le_refl _)⟩

end Delegation.Experiment
