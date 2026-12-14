import Delegation.Trade
import Delegation.Risk
import Delegation.Load

/-!
Two kinds of resource account. Sum an arbitrary nonnegative charge
on the realized paths, or bound the largest consumption by any one
path. A pathwise cap includes cases with zero frequency in the totals.
-/
namespace Delegation.Accounts
open Planner Acquire Pareto

variable {W Q A : Type} {k : Nat} (t : Task W Q A)

def high (f : Q → Nat) : Score.Rule (List W × Nat) Q A where
  leaf _ _ := 0
  fork s q x y := if s.1.isEmpty then 0 else f q + max x y
  monotone := by
    intro s q i j a b l h
    split <;> omega

def maximum (f : Q → Nat) (ws : List W) (p : Plan Q A) :=
  Score.charge (game t) (high f) (ws,0) p

theorem peak_iff (f : Q → Nat) (ws : List W) (b : Nat) (p : Plan Q A) (c : Nat) :
    Score.charge (game t) (high f) (ws,b) p ≤ c ↔
      ∀ w, w ∈ ws → Load.total (trace t w p) f ≤ c := by
  induction p generalizing ws b c with
  | stop a => simp [Score.charge,high,trace,Load.total]
  | ask q l r il ir =>
    change (if ws.isEmpty then 0 else f q +
      max (Score.charge (game t) (high f) (branch t ws q false,b-fee t q) l)
        (Score.charge (game t) (high f) (branch t ws q true,b-fee t q) r)) ≤ c ↔ _
    by_cases empty : ws = []
    · simp [empty]
    rw [if_neg (by simp [empty])]
    have one (w : W) : Load.total (trace t w (.ask q l r)) f =
        f q + if t.read q w then Load.total (trace t w r) f else Load.total (trace t w l) f := by
      cases h : t.read q w <;> simp [trace,h,Load.total]
    constructor
    · intro budget w mem
      have left := (il (branch t ws q false) (b-fee t q) (c - f q)).mp (by omega)
      have right := (ir (branch t ws q true) (b-fee t q) (c - f q)).mp (by omega)
      rw [one]
      cases h : t.read q w
      · have := left w ((in_branch t).mpr ⟨mem,h⟩)
        simp only [Bool.false_eq_true,if_false]; omega
      · have := right w ((in_branch t).mpr ⟨mem,h⟩)
        simp only [if_true]; omega
    · intro allowed
      have initial : f q ≤ c := by
        obtain ⟨w,mem⟩ := List.exists_mem_of_ne_nil _ empty
        have ok := allowed w mem
        rw [one] at ok
        omega
      have left : Score.charge (game t) (high f) (branch t ws q false,b-fee t q) l ≤ c-f q := by
        rw [il]
        intro w mem
        obtain ⟨yes,e⟩ := (in_branch t).mp mem
        have ok := allowed _ yes
        simp only [one,e,Bool.false_eq_true,if_false] at ok
        omega
      have right : Score.charge (game t) (high f) (branch t ws q true,b-fee t q) r ≤ c-f q := by
        rw [ir]
        intro w mem
        obtain ⟨yes,e⟩ := (in_branch t).mp mem
        have ok := allowed _ yes
        simp only [one,e,if_true] at ok
        omega
      omega

inductive Account (W Q : Type)
  | peak (f : Q → Nat)
  | sum (f : W → Q → Nat)

def rule : Account W Q → Score.Rule (List W × Nat) Q A
  | .peak f => high f
  | .sum f => Load.rule f

def value (ws : List W) (p : Plan Q A) : Account W Q → Nat
  | .peak f => maximum t f ws p
  | .sum f => Load.cost t f ws p

theorem charge_correct (ws : List W) (b : Nat) (p : Plan Q A) (r : Account W Q) :
    Score.charge (game t) (rule r) (ws,b) p = value t ws p r := by
  cases r with
  | sum f => exact Load.charge_eq t f ws b p
  | peak f =>
    rw [value,maximum,rule]
    exact Nat.le_antisymm ((peak_iff _ _ _ _ _ _).mpr ((peak_iff _ _ _ _ _ _).mp (Nat.le_refl _)))
      ((peak_iff _ _ _ _ _ _).mpr ((peak_iff _ _ _ _ _ _).mp (Nat.le_refl _)))

theorem monotone {ws : List W} {p q : Plan Q A}
    (sub : ∀ w, w ∈ ws → (trace t w p).Sublist (trace t w q)) (r : Account W Q) :
    value t ws p r ≤ value t ws q r := by
  cases r with
  | sum f => exact Load.mono (fun w hw => Load.sublist (f w) (sub w hw))
  | peak f =>
    rw [value,value,maximum,maximum,peak_iff]
    intro w hw
    exact Nat.le_trans (Load.sublist f (sub w hw))
      ((peak_iff t f ws 0 q _).mp (Nat.le_refl _) _ hw)

variable (rs : Fin k → Account W Q) (ws : List W) (deadline : Nat)

def goal : Goal k (Plan Q A) :=
  fun z => Works t ws deadline z.2 ∧ ∀ i, z.1 i = value t ws z.2 (rs i)

def solve :=
  Trade.solve (game t) (fun i => rule (rs i)) deadline (ws,deadline)

theorem frontier (full : Full t) : Frontier (goal t rs ws deadline) (solve t rs ws deadline) := by
  have raw := Trade.frontier (game t) (fun i => rule (rs i)) deadline (ws,deadline)
  refine ⟨?_,?_,raw.sparse⟩
  · intro z mem
    obtain ⟨fit,eq⟩ := raw.sound _ mem
    refine ⟨valid_works t fit.1,fun i => ?_⟩
    rw [eq]
    exact charge_correct _ _ _ _ _
  · rintro ⟨v,p⟩ ⟨valid,eq⟩
    obtain ⟨q,fit,sub⟩ := prune t full valid
    obtain ⟨z,present,better⟩ := raw.covers
      (Trade.evaluate (game t) (fun i => rule (rs i)) (ws,deadline) q,q) ⟨fit,rfl⟩
    refine ⟨z,present,fun i => Nat.le_trans (better i) ?_⟩
    change Score.charge (game t) (rule (rs i)) (ws,deadline) q ≤ _
    rw [charge_correct,eq i]
    exact monotone _ (fun w hw => (sub w hw).2) _

end Delegation.Accounts
