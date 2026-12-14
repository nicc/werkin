import Delegation.ThreeClocks

/-!
Dynamic program for the entire time versus record frontier. For each
deadline, all free coordinates are interchangeable. After b replies
the continuation depends only on their number of true values.
-/
namespace Delegation.Symmetric
open Thresholds

def fan : Nat → Keys → (Keys → Nat) → Nat
  | 0,K,C => C K
  | b+1,K,C => fan b K C + fan b (lower K) C

def cheapest (f : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0,f 0)
  | n+1 =>
    let z := cheapest f n
    let y := f (n+1)
    if y < z.2 then (n+1,y) else z

theorem minimize (f : Nat → Nat) (n : Nat) :
    (cheapest f n).1 ≤ n ∧ (cheapest f n).2 = f (cheapest f n).1 ∧
      ∀ i, i ≤ n → (cheapest f n).2 ≤ f i := by
  induction n with
  | zero => simp [cheapest]
  | succ n ih =>
    rw [cheapest]
    obtain ⟨hi,eq,low⟩ := ih
    split
    · rename_i better
      refine ⟨Nat.le_refl _,rfl,?_⟩
      intro i l
      by_cases e : i = n+1
      · simp [e]
      · exact Nat.le_trans (Nat.le_of_lt better) (low _ (by omega))
    · refine ⟨by omega,eq,?_⟩
      intro i l
      by_cases e : i = n+1
      · rw [e]; omega
      · exact low _ (by omega)

def plan : Nat → Nat → Keys → Nat × Nat
  | 0,_,_ => (0,1)
  | d+1,n,K =>
    let f := fun b => fan b K (fun L => (plan d (n-b) L).2)
    if d = 0 then
      let b := if active n K then n else 0
      (b,f b)
    else cheapest f n

def width (d n : Nat) (K : Keys) := (plan d n K).1
def cost (d n : Nat) (K : Keys) := (plan d n K).2
def offer (d n : Nat) (K : Keys) (b : Nat) := fan b K (cost d (n-b))

theorem valid (d n : Nat) (K : Keys) :
    width (d+1) n K ≤ n ∧ cost (d+1) n K = offer d n K (width (d+1) n K) := by
  unfold width cost
  rw [plan]
  split
  · cases h : active n K <;> simp [offer,cost,h] <;> rfl
  · exact ⟨(minimize _ _).1,(minimize _ _).2.1⟩

theorem last (n : Nat) (K : Keys) : width 1 n K = if active n K then n else 0 := by
  simp [width,plan]

theorem test {n b d : Nat} {K : Keys} (room : b ≤ n)
    (permitted : d = 0 → active n K = true → n = b) :
    cost (d+1) n K ≤ offer d n K b := by
  by_cases z : d = 0
  · subst d
    rw [(valid 0 _ _).2,last]
    cases h : active n K
    · have one (j : Nat) (L : Keys) : fan j L (cost 0 (n-b)) = 2^j := by
        induction j generalizing L with
        | zero => rfl
        | succ j ih => rw [fan,ih,ih,Nat.pow_succ]; omega
      simp only [offer,one,Bool.false_eq_true,if_false]
      exact Nat.two_pow_pos _
    · simp [permitted rfl h]
  · unfold cost
    rw [plan,if_neg z]
    exact (minimize _ _).2.2 _ room

end Delegation.Symmetric
