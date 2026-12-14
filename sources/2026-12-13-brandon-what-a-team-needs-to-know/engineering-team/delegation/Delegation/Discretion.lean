import Delegation.Core

namespace Delegation

variable {E I H L A M : Type}

/-- A family of decisions in one worker's local context with no common action.
The predicate indexes events; it need not be a pair or even finite. -/
def Obstruction (t : Team E I H L) (d : Nat) (ok : E → A → Prop) (S : E → Prop) : Prop :=
  (∃ i l, ∀ e, S e → t.age e ≤ d ∧ t.actor e = i ∧ t.localView e = l) ∧
  ¬ ∃ a, ∀ e, S e → ok e a

/-- Discretion replaces edge separation by splitting every obstructing family. -/
theorem can_iff_split [Nonempty A] (t : Team E I H L) (d : Nat)
    (msg : H → M) (ok : E → A → Prop) :
    Can t d msg ok ↔ ∀ S, Obstruction t d ok S →
      ∃ e f, S e ∧ S f ∧ msg (t.start e) ≠ msg (t.start f) := by
  classical
  constructor
  · rintro ⟨p, valid⟩ S ⟨⟨i, l, cell⟩, blocked⟩
    apply Classical.byContradiction
    intro mono
    apply blocked
    by_cases has : ∃ e, S e
    · obtain ⟨e, he⟩ := has
      refine ⟨p i (msg (t.start e)) l, ?_⟩
      intro f hf
      obtain ⟨age, act, loc⟩ := cell f hf
      have same : msg (t.start f) = msg (t.start e) :=
        Classical.byContradiction (fun ne => mono ⟨f, e, hf, he, ne⟩)
      simpa only [act, loc, same] using valid f age
    · exact ⟨Classical.choice inferInstance, fun e h => (has ⟨e,h⟩).elim⟩
  · intro split
    apply (can_iff_common t d msg ok).mpr
    intro i m l
    apply Classical.byContradiction
    intro blocked
    let S := fun e => t.age e ≤ d ∧ t.actor e = i ∧ msg (t.start e) = m ∧ t.localView e = l
    have obs : Obstruction t d ok S := by
      refine ⟨⟨i, l, fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩, ?_⟩
      rintro ⟨a, ha⟩
      exact blocked ⟨a, fun e he hi hm hl => ha e ⟨he, hi, hm, hl⟩⟩
    obtain ⟨e,f,he,hf,ne⟩ := split S obs
    exact ne (he.2.2.1.trans hf.2.2.1.symm)

namespace Triangle

-- Three cases, each prohibiting one different action.
abbrev Case := Fin 3
def team : Team Case Unit Case Unit := ⟨fun _ => (), id, fun _ => (), fun _ => 0⟩
def ok (e a : Case) := a ≠ e

theorem pairs : ∀ e f : Case, ∃ a : Case, a ≠ e ∧ a ≠ f := by
  intro e f
  by_cases h : (0 : Case) ≠ e ∧ (0 : Case) ≠ f
  · exact ⟨0, h⟩
  by_cases g : (1 : Case) ≠ e ∧ (1 : Case) ≠ f
  · exact ⟨1, g⟩
  exact ⟨2, by unfold Case at *; omega⟩

theorem constant_fails : ¬ Can team 0 (fun _ => ()) ok := by
  rintro ⟨p, h⟩
  exact h (p () () ()) (Nat.le_refl _) rfl

theorem one_bit_suffices : Can team 0 (fun e => decide (e = 0)) ok := by
  refine ⟨fun _ zero _ => if zero then 1 else 0, ?_⟩
  intro e _
  change (if decide (e = 0) then (1 : Case) else 0) ≠ e
  by_cases h : e = 0
  · simp [h]
  · simpa only [decide_eq_true_eq, if_neg h] using Ne.symm h

end Triangle
end Delegation
