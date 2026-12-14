import Delegation.Score
import Delegation.Paths

/-! Optimize total workload charge subject to a hard worst-case deadline.
Charge can count human interruptions, measured CPU work, or be multiplied
by a case frequency. Zero-frequency cases still enforce correctness. -/
namespace Delegation.Load
open Planner Acquire

variable {W Q A : Type}

/-- Addition over explicit finite workloads. Repetitions encode frequency. -/
def total (ws : List W) (f : W → Nat) : Nat := (ws.map f).sum

theorem mono {ws : List W} {f g : W → Nat} (h : ∀ w, w ∈ ws → f w ≤ g w) :
    total ws f ≤ total ws g := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun u mem => h u (List.mem_cons_of_mem _ mem)))

theorem sublist {xs ys : List Q} (f : Q → Nat) (h : xs.Sublist ys) :
    total xs f ≤ total ys f := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons₂ a _ ih => exact Nat.add_le_add_left ih _

variable (t : Task W Q A) (meter : W → Q → Nat)

def path (w : W) (p : Plan Q A) : Nat := total (trace t w p) (meter w)

def cost (ws : List W) (p : Plan Q A) : Nat := total ws fun w => path t meter w p

def rule : Score.Rule (List W × Nat) Q A where
  leaf _ _ := 0
  fork s q l r := total s.1 (fun w => meter w q) + (l+r)
  monotone := fun _ _ _ _ _ _ hl hr => Nat.add_le_add_left (Nat.add_le_add hl hr) _

theorem branch_sum (ws : List W) (q : Q) (l r : Plan Q A) :
    cost t meter ws (.ask q l r) =
      total ws (fun w => meter w q) +
       (cost t meter (branch t ws q false) l + cost t meter (branch t ws q true) r) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have step (p : Plan Q A) (xs : List W) :
        cost t meter (w::xs) p = path t meter w p + cost t meter xs p := rfl
    have expand : path t meter w (.ask q l r) =
        meter w q + if t.read q w then path t meter w r else path t meter w l := by
      cases e : t.read q w <;> simp [path,trace,e,total]
    have byCase (b : Bool) : branch t (w::ws) q b =
        if t.read q w == b then w :: branch t ws q b else branch t ws q b := by
      simp [branch,List.filter_cons]
    rw [step,expand,ih,byCase,byCase]
    change _ = meter w q + total ws (fun u => meter u q) + _
    cases e : t.read q w <;> simp [e,step] <;> omega

theorem charge_eq (ws : List W) (b : Nat) (p : Plan Q A) :
    Score.charge (game t) (rule meter) (ws,b) p = cost t meter ws p := by
  induction p generalizing ws b with
  | stop a =>
    change 0 = cost t meter ws (.stop a)
    induction ws with
    | nil => rfl
    | cons w ws ih => exact (congrArg (0 + ·) ih).trans rfl
  | ask q l r il ir =>
    change total ws (fun w => meter w q) +
      (Score.charge (game t) (rule meter) (branch t ws q false,b - fee t q) l +
       Score.charge (game t) (rule meter) (branch t ws q true,b - fee t q) r) = _
    rw [il,ir,branch_sum]

def synthesize (ws : List W) (budget : Nat) :=
  Score.solve (game t) (rule meter) budget (ws,budget)

/-- Optimal among *all* finite decision trees, with repetitions and infeasible
branches permitted in competitors. Pruning preserves decisions and lowers cost. -/
theorem optimal (full : Full t) {ws : List W} {b c : Nat} {p : Plan Q A}
    (result : synthesize t meter ws b = some (c,p)) :
    Works t ws b p ∧ cost t meter ws p = c ∧
      ∀ alt, Works t ws b alt → c ≤ cost t meter ws alt := by
  obtain ⟨fit,eq,best⟩ := Score.optimal (game t) (rule meter) result
  refine ⟨valid_works t fit.1, ?_, ?_⟩
  · exact (charge_eq t meter ws b p).symm.trans eq
  · intro alt ok
    obtain ⟨trim,valid,sub⟩ := prune t full ok
    have le := best trim valid
    rw [charge_eq] at le
    exact Nat.le_trans le (mono fun w hw => sublist (meter w) (sub w hw).2)

theorem failure_iff (full : Full t) (ws : List W) (b : Nat) :
    synthesize t meter ws b = none ↔ ¬ ∃ p, Works t ws b p := by
  rw [synthesize,Score.failure_iff,solvable_iff t full]

end Delegation.Load
