import Delegation.Orbit

/-!
All hidden defect classes have the same expected detection target.
The all-clear case is possible and is always processed correctly.
The exact optimal common target is a rational number.
-/
namespace Delegation.Orbit
open Completion Detection Lottery Load

variable {X : Type} (g : Suite X)
variable {ws : List X}

def cap (g : Suite X) (ws : List X) (t : Nat) :=
  g.scale * base g ws ≤ 2*duration g ws*t

theorem scalar (ws : List X) (t : Nat) :
    total ws (budget g (fun _ => t)) = 2*duration g ws*t := by
  unfold budget duration
  rw [Sums.right,Sums.left]

theorem positive (live : ws ≠ []) (pos : ∀ i, i ∈ ws → 0 < g.time i) :
    0 < duration g ws := by
  obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil _ live
  exact Nat.lt_of_lt_of_le (pos x h) (Sums.item _ h)

variable [DecidableEq X]

theorem sufficient (clean : ws.Nodup) (live : ws ≠ [])
    (pos : ∀ i, i ∈ ws → 0 < g.time i) {t : Nat} (bound : cap g ws t) :
    Meets g ws (budget g (fun _ => t)) (rotations g [] ws) := by
  constructor
  · rw [weight]; exact positive _ live pos
  · simpa using (all g [] ws)
  · intro i mem
    apply (bound_factor g _ (finish g i) _ i (pos i mem)).mpr
    have eq := equal_time g clean mem
    rw [weight]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    change g.scale * base g ws ≤ _ at bound
    rw [← eq,Nat.mul_left_comm, Nat.mul_assoc 2 (duration g ws)] at bound
    exact bound

theorem exact (clean : ws.Nodup) (live : ws ≠ [])
    (pos : ∀ i, i ∈ ws → 0 < g.time i) (t : Nat) :
    (∃ l, Fair g ws (fun _ => t) l) ↔ cap g ws t := by
  constructor
  · rintro ⟨_,ok⟩
    have h := Detection.required _ ok ws (Subset.full clean)
    rw [scalar] at h
    exact h
  · intro h
    exact ⟨_,(Detection.ordered _ pos (sufficient _ clean live pos h)).1⟩

theorem common (clean : ws.Nodup) (live : ws ≠ [])
    (pos : ∀ i, i ∈ ws → 0 < g.time i) (t hard : Nat) :
    (∃ l, Fair g ws (fun _ => t) l ∧ Deadline g l hard) ↔
      g.scale * (duration g ws * duration g ws + squares g ws) ≤
      2*duration g ws*t ∧ duration g ws ≤ hard := by
  rw [both _ clean pos,← characterize _ clean pos,exact _ clean live pos]
  rfl

end Delegation.Orbit
