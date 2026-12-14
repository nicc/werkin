import Delegation.Phases

/-!
Smallest common relaxation of the team's requested detection targets.
The same cumulative groups certify every uniform additive change.
-/
namespace Delegation.TargetGroups
open Completion Load Detection Subset

variable {X : Type} (g : Suite X) {ws xs : List X} {h : X → Nat} {d : Nat}

def raise (h : X → Nat) (d : Nat) (i : X) := h i + d

def deficit (h : X → Nat) (xs : List X) :=
  let value := need g xs - total xs (budget g h)
  if value = 0 then 0 else (value-1)/(2*duration g xs)+1

def delay (ws : List X) (h : X → Nat) := Session.peak (deficit g h) (groups ws h)

theorem increment (h : X → Nat) (d : Nat) (xs : List X) :
    total xs (budget g (raise h d)) =
      total xs (budget g h) + 2*duration g xs*d := by
  rw [← Orbit.scalar,← Sums.add]
  exact Sums.congr (fun _ _ => Nat.mul_add _ _ _)

theorem amount (pos : ∀ i, 0 < g.time i) (h : X → Nat) (d : Nat) (xs : List X) :
    deficit g h xs ≤ d ↔ need g xs ≤ total xs (budget g (raise h d)) := by
  rw [increment]
  by_cases nil : xs = []
  · subst xs; simp [deficit,Completion.nil]
  have den := Nat.mul_pos (by decide : 0 < 2) (Orbit.positive g nil (fun i _ => pos i))
  dsimp only [deficit]
  split
  · omega
  · rw [Nat.mul_comm (2*duration g xs)]
    exact (Nat.div_lt_iff_lt_mul den).trans (by omega)

theorem offset (ws : List X) (h : X → Nat) (q d : Nat) :
    due ws (raise h d) (q+d) = due ws h q := by simp [due,raise]

theorem cumulative (pos : ∀ i, 0 < g.time i) (ws : List X) (h : X → Nat) (d : Nat) :
    delay g ws h ≤ d ↔ Groups g ws (raise h d) := by
  rw [delay,Session.peak_iff]
  constructor
  · intro all j
    by_cases le : d ≤ j
    · have eq : due ws (raise h d) j = due ws h (j-d) := by
        have r := offset ws h (j-d) d
        rwa [Nat.sub_add_cancel le] at r
      rw [eq]
      exact (amount g pos h d _).mp (all _ (appears _ _ _))
    · have nil : due ws (raise h d) j = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i mem
        have := ((here j).mp mem).2
        unfold raise at this; omega
      rw [nil,Completion.nil]; exact Nat.zero_le _
  · intro ok xs mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    have shifted := ok (q+d)
    rw [offset] at shifted
    exact (amount g pos h d _).mpr shifted

variable [DecidableEq X]

theorem uniform (pos : ∀ i, 0 < g.time i) (clean : ws.Nodup) (h : X → Nat) (d : Nat) :
    (∃ l, Fair g ws (raise h d) l) ↔ delay g ws h ≤ d := by
  rw [exact g clean (fun i _ => pos i),cumulative g pos]

theorem best (pos : ∀ i, 0 < g.time i) (clean : ws.Nodup) (h : X → Nat) :
    (∃ l, Fair g ws (raise h (delay g ws h)) l) ∧
      ∀ d, d < delay g ws h → ¬ ∃ l, Fair g ws (raise h d) l := by
  refine ⟨(uniform g pos clean _ _).mpr (Nat.le_refl _),?_⟩
  exact fun _ lt ok => Nat.not_le_of_lt lt ((uniform _ pos clean _ _).mp ok)

end Delegation.TargetGroups
