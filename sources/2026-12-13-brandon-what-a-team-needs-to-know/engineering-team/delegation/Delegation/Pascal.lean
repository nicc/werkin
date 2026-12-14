import Delegation.Bits

namespace Delegation

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,choose,ih,Nat.add_comm]

theorem choose_marked (n k : Nat) :
    (k+1)*choose (n+1) (k+1) = (n+1)*choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero => rw [choose_one,choose,Nat.one_mul,Nat.mul_one]
    | succ k =>
      rw [choose,Nat.mul_add,ih (k+1),Nat.succ_mul (k+1),ih k,
        Nat.succ_mul (n+1) (choose (n+1) (k+1))]
      rw [Nat.add_right_comm,← Nat.mul_add,← choose.eq_3]

/-- Product recursion for evaluating large binomial coefficients
without building the whole Pascal triangle. -/
def fastChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => ((n+1)*fastChoose n k)/(k+1)

theorem fastChoose_eq (n k : Nat) : fastChoose n k = choose n k := by
  induction k generalizing n with
  | zero => rw [fastChoose,choose]
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [fastChoose,ih,← choose_marked,Nat.mul_comm (k+1),Nat.mul_div_cancel _ (Nat.zero_lt_succ _)]

namespace Bits

def weight : (n : Nat) → Bits n → Nat
  | 0, _ => 0
  | n+1, (false,x) => weight n x
  | n+1, (true,x) => weight n x + 1

def hit (n k : Nat) : Bits n → Bool := fun x => decide (weight n x = k)

def layer (n k : Nat) := (all n).filter (hit n k)

theorem layer_mem {n k : Nat} (x : Bits n) : x ∈ layer n k ↔ weight n x = k := by
  rw [layer,List.mem_filter]
  simp [hit,complete x]

theorem layer_size (n k : Nat) : (layer n k).length = choose n k := by
  unfold layer
  rw [← List.countP_eq_length_filter]
  induction n generalizing k with
  | zero =>
    cases k <;> simp [all,hit,weight,choose]
  | succ n ih =>
    rw [all,List.countP_append,List.countP_map,List.countP_map]
    have left : hit (n+1) k ∘ (false, ·) = hit n k := rfl
    rw [left,ih]
    cases k with
    | zero =>
      have right : (all n).countP (hit (n+1) 0 ∘ (true, ·)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x _
        simp [Function.comp_def,hit,weight]
      rw [right,Nat.add_zero,choose,choose]
    | succ k =>
      have right : hit (n+1) (k+1) ∘ (true, ·) = hit n k := by
        funext x
        simp [Function.comp_def,hit,weight]
      rw [right,ih,choose,Nat.add_comm]

end Bits
end Delegation
