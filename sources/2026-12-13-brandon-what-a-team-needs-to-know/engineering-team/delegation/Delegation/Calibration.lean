import Delegation.Cadence
import Delegation.Signed
import Delegation.Drift

namespace Delegation.Rounds.Live

theorem moving_numbers :
    cap (pooled 4 [] 6) = 9 ∧ cap (pooled 4 [2] 6) = 49 ∧
    cap (pooled 4 [2,2] 6) = 104 ∧ cap (pooled 4 [2,2,2] 6) = 165 ∧
    cap (pooled 4 [2,2,2,2] 6) = 216 := by decide

theorem optimal_layout :
    chosen 4 [2,2,2,2] 6 = [(1,2),(1,2),(2,2),(2,2)] ∧
    cap (fixed 4 [(2,2),(2,2),(1,2),(1,2)]) = 192 := by decide

theorem recovery_example (low : Nat) :
    (∃ p, Works (pooled 4 [2,2] 6) p low 81) ∧
    ¬ (∃ p, Robust p 2 6 81 2 4) := by
  rw [frontier,drift_frontier]
  decide

/-- Two simultaneous comparisons each step can track a target changing
by ±3 only at tolerance ≥ 4, even with arbitrary memory. -/
theorem two_cuts (t : Nat) (low : Int) :
    Sustainable t 2 3 low 1 ↔ 4 ≤ t := by
  rw [signed_frontier (by decide) (by decide)]
  omega

end Delegation.Rounds.Live
