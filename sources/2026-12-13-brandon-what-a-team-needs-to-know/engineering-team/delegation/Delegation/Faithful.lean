import Delegation.Relay

/-!
An unreachable bit must introduce no proof obligation. Compare the
total game to literal execution, where only a listed case occurs and
the bit is the unique value of the selected function. A controller may
remember the public mode and redirect a dummy edge to the live one.
-/
namespace Delegation.Factory
open Dickson

variable {d k : Nat} {W Q A S M : Type} (t : Work d k W Q A S)

def Real (a : Energy.Machine M (Policy Q A S)) : Nat → M → Position d k → Prop
  | 0,_,_ => True
  | n+1,m,x => (system t).valid x.mode (a.action m) ∧
      ∀ w, w ∈ t.cases x.mode →
        let b := t.report x.mode (a.action m).1 w
        Session.Sufficient (system t) x (a.action m) b w ∧
        Real a n (a.next m b) (Session.actual (system t) x (a.action m) b w)

def redirect (u : Fin d) (s : S) (b : Bool) :=
  if (t.cases u).any (fun w => t.report u s w == b) then b else !b

theorem correct_bit {u : Fin d} {s : S} {b : Bool} {w : W} (mem : w ∈ branch t u s b) :
    redirect t u s b = t.report u s w := by
  have listedCase := listed _ mem
  unfold redirect
  split
  · rename_i yes
    obtain ⟨v,hv,e⟩ := List.any_eq_true.mp yes
    have hit : v ∈ (t.cases u).filter (fun w => t.report u s w == b) := List.mem_filter.mpr ⟨hv,e⟩
    rw [branch] at mem
    split at mem
    · rename_i nil
      simp [List.isEmpty_iff.mp nil] at hit
    · exact (beq_iff_eq.mp (List.mem_filter.mp mem).2).symm
  · rename_i no
    have neq : t.report u s w ≠ b := fun eq =>
      no (List.any_eq_true.mpr ⟨w,listedCase,beq_iff_eq.mpr eq⟩)
    cases b <;> cases h : t.report u s w <;> simp_all

def normalize (a : Energy.Machine M (Policy Q A S)) :
    Energy.Machine (Fin d × M) (Policy Q A S) where
  action i := a.action i.2
  next i b := (t.next i.1, a.next i.2 (redirect t i.1 (a.action i.2).1 b))

variable {a : Energy.Machine M (Policy Q A S)} {n : Nat} {m : M} {x : Position d k}

theorem literal (ok : Session.Handles (system t) a n m x) : Real t a n m x := by
  induction n generalizing m x with
  | zero => trivial
  | succ n ih =>
    refine ⟨ok.1,?_⟩
    intro w hw
    obtain ⟨pay,rest⟩ := ok.2 _ w (observed t hw _)
    exact ⟨pay,ih rest⟩

theorem totalized (ok : Real t a n m x) :
    Session.Handles (system t) (normalize t a) n (x.mode,m) x := by
  induction n generalizing m x with
  | zero => trivial
  | succ n ih =>
    refine ⟨ok.1,?_⟩
    intro b w hw
    change w ∈ branch t x.mode (a.action m).1 b at hw
    obtain ⟨pay,rest⟩ := ok.2 w (listed t hw)
    refine ⟨pay,?_⟩
    simp only [normalize,correct_bit t hw]
    exact ih rest

variable [DecidableEq W]

theorem synthesis_iff (ok : WellFormed t) (x : Position d k) :
    (∃ rows, plan t x = .ok rows) ↔
      ∃ M : Type, ∃ a : Energy.Machine M (Policy Q A S), ∃ m, ∀ n, Real t a n m x := by
  rw [synthesized t ok]
  constructor
  · rintro ⟨Z,p,i,good⟩
    exact ⟨Z,p,i,fun h => literal _ (good h)⟩
  · rintro ⟨Z,p,i,good⟩
    exact ⟨Fin d × Z,normalize t p,(x.mode,i),fun h => totalized _ (good h)⟩

theorem no_controller (ok : WellFormed t) (miss : plan t x = .error n) :
    ¬ Real t a n m x :=
  fun safe => impossible _ ok miss _ _ (totalized t safe)

end Delegation.Factory
