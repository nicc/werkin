import Delegation.Memo
import Delegation.Horizon
import Delegation.Safeguard

/-!
Tabulation specializes to both fastest delivery and indefinite
safeguarding. Each program returns the same value as its specification.
-/
namespace Delegation.Experiment
open Planner Attractor

variable {W Q A : Type} (t : Task W Q A)

def combine (prev : List W → Option (Score.Entry Q A)) (ws : List W) :=
  Score.best (Score.leaves (game t) (clock t) ws ++
    ((game t).moves ws).filterMap fun q =>
      Score.weigh (clock t) ws q (fun b => prev (update t ws q b)))

theorem leaves_same {xs ys : List W} (same : Same xs ys) :
    Score.leaves (game t) (clock t) xs = Score.leaves (game t) (clock t) ys := by
  simp only [Score.leaves,same_terminal t same,clock]

theorem combine_same {prev : List W → Option (Score.Entry Q A)} (ok : Memo.Consistent prev) :
    Memo.Consistent (combine t prev) := by
  intro xs ys same
  have eq : (fun q => Score.weigh (clock t) xs q (fun b => prev (update t xs q b))) =
      (fun q => Score.weigh (clock t) ys q (fun b => prev (update t ys q b))) := by
    funext q
    have sub : (fun b => prev (update t xs q b)) = (fun b => prev (update t ys q b)) :=
      funext fun b => ok _ _ (same_update t same q b)
    rw [sub]
    rfl
  rw [combine,combine,leaves_same t same,same_moves t same,eq]

theorem solve_same (k : Nat) : Memo.Consistent (Score.solve (game t) (clock t) k) := by
  induction k with
  | zero =>
    intro xs ys same
    rw [Score.solve,Score.solve,leaves_same t same]
  | succ n ih => exact combine_same t ih

variable [DecidableEq W]

def survival (worlds : List W) :=
  Memo.evaluate (subsets worlds) false (fun _ => true)
    (advance (game t)) (2^worlds.length)

theorem survival_eq {worlds : List W} (enum : ∀ w, w ∈ worlds) :
    survival t worlds = stage (game t) true (2^worlds.length) :=
  Memo.table_eq (complete_tests enum) false (stage (game t) true)
    (advance (game t)) (fun n _ _ eq => same_stage t eq true n) (fun _ => rfl) _

theorem survival_exact [Nonempty A] (all : Full t)
    {worlds : List W} (enum : ∀ w, w ∈ worlds) (ws : List W) :
    survival t worlds ws = true ↔ ∃ p, Always t ws p := by
  rw [survival_eq t enum,decidable_guard t all enum]

variable [DecidableEq Q] [DecidableEq A]

def quickest (worlds : List W) :=
  Memo.evaluate (subsets worlds) none (Score.solve (game t) (clock t) 0)
    (combine t) (2^worlds.length - 1)

theorem quickest_eq {worlds : List W} (enum : ∀ w, w ∈ worlds) :
    quickest t worlds = unbounded t (2^worlds.length) :=
  Memo.table_eq (complete_tests enum) none (Score.solve (game t) (clock t))
    (combine t) (solve_same t) (fun _ => rfl) _

theorem quickest_optimal (all : Full t)
    {worlds : List W} (enum : ∀ w, w ∈ worlds) {ws : List W} {v : Nat} {p : Plan Q A}
    (hit : quickest t worlds ws = some (v,p)) :
    Sure t ws v p ∧ height p < 2^worlds.length ∧ ∀ d, Possible t ws d → v ≤ d :=
  deadline_free t all enum (by rwa [← quickest_eq t enum])

theorem quickest_none (all : Full t) {worlds : List W} (enum : ∀ w, w ∈ worlds) (ws : List W) :
    quickest t worlds ws = none ↔ ∀ d, ¬ Possible t ws d := by
  rw [quickest_eq t enum,no_deadline t all enum]

end Delegation.Experiment
