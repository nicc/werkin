import Delegation.Core

/-! Joint postconditions are different from one required action per event.
Two workers can each perform the same job. At least one is available.
The goal is exactly one execution, by an available worker. -/
namespace Delegation.Coordination

inductive Situation where
  | leftOnly | rightOnly | both

def leftUp : Situation → Bool
  | .rightOnly => false
  | _ => true

def rightUp : Situation → Bool
  | .leftOnly => false
  | _ => true

def Good (s : Situation) (a b : Bool) : Prop :=
  (a = true → leftUp s = true) ∧ (b = true → rightUp s = true) ∧ a ≠ b

variable {M : Type}
def Coordinated (msg : Situation → M) : Prop :=
  ∃ left right : M → Bool → Bool,
    ∀ s, Good s (left (msg s) (leftUp s)) (right (msg s) (rightUp s))

/-- Exactly characterize which messages enable coordination. The signal
must resolve at least one worker's ambiguity about the other's availability. -/
theorem coordination_iff (msg : Situation → M) :
    Coordinated msg ↔ msg .both ≠ msg .leftOnly ∨ msg .both ≠ msg .rightOnly := by
  classical
  constructor
  · rintro ⟨l, r, h⟩
    by_cases eq : msg .both = msg .leftOnly
    · right
      intro eq'
      have hl := h .leftOnly
      have hr := h .rightOnly
      have hb := h .both
      simp only [Good, leftUp, rightUp, ← eq, ← eq'] at hl hr hb
      cases a : l (msg .both) true <;> cases b : r (msg .both) true <;>
        simp [a, b] at hl hr hb
    · exact Or.inl eq
  · rintro (hl|hr)
    · refine ⟨fun m up => up && decide (m ≠ msg .both), fun _ up => up, ?_⟩
      intro s
      cases s <;> simp [Good, leftUp, rightUp, Ne.symm hl]
    · refine ⟨fun _ up => up, fun m up => up && decide (m ≠ msg .both), ?_⟩
      intro s
      cases s <;> simp [Good, leftUp, rightUp, Ne.symm hr]

theorem no_message_fails : ¬ Coordinated (fun _ => ()) := by
  simp [coordination_iff]

theorem one_bit_suffices : Coordinated leftUp := by
  exact (coordination_iff _).mpr (Or.inr (by decide))

end Delegation.Coordination
