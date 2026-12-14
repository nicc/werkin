import Delegation.Compaction

/-!
Per-job uncertainty sets can be misleading when hidden state persists.
A red or blue charge is possible at each position in both models.
One model alternates colors from an unknown phase. The other may
repeat a color. Neither produces informative public reports.
-/
namespace Delegation.Persistence
open Pareto Compaction

def cost (b : Bool) := if b then pair 2 0 else pair 0 2
def can (x : Cost 2) (b : Bool) := ∀ i, cost b i ≤ x i + 1
def next (x : Cost 2) (b : Bool) : Cost 2 := fun i => x i + 1 - cost b i

def alternating : Nat → Bool → Cost 2 → Prop
  | 0,_,_ => True
  | n+1,b,x => can x b ∧ alternating n (!b) (next x b)

def fresh : Nat → Cost 2 → Prop
  | 0,_ => True
  | n+1,x => ∀ b, can x b ∧ fresh n (next x b)

theorem two (b : Bool) :
    can (pair 1 1) b ∧ can (next (pair 1 1) b) (!b) ∧
    next (next (pair 1 1) b) (!b) = pair 1 1 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    cases b <;> simp [pair,cost] <;> split <;> decide
  · intro i
    cases b <;> simp [pair,cost,next] <;> split <;> decide
  · funext i
    cases b <;> simp [pair,cost,next] <;> split <;> decide

theorem stable (n : Nat) (b : Bool) : alternating n b (pair 1 1) := by
  match n with
  | 0 => trivial
  | 1 => exact ⟨(two b).1,trivial⟩
  | n+2 =>
    refine ⟨(two b).1,(two b).2.1,?_⟩
    rw [(two b).2.2,Bool.not_not]
    exact stable n b

theorem runs_out {n : Nat} {x : Cost 2} (ok : fresh n x) : n ≤ x 0 := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    have canPay := (ok true).1 0
    have nextTime := ih (ok true).2
    simp [next,cost,pair] at canPay nextTime
    omega

theorem contrast :
    (∀ n b, alternating n b (pair 1 1)) ∧ (∀ x, ¬ fresh (x 0 + 1) x) :=
  ⟨stable,fun _ h => Nat.not_succ_le_self _ (runs_out h)⟩

end Delegation.Persistence
