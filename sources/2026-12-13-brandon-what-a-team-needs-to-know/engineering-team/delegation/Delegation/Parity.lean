import Delegation.Sketching

/-! Binary differences let us reason about infrastructure comparisons as
a finite set of obligations. A row detects a pair iff its parity is true on
the difference. -/
namespace Delegation.Fingerprint

def zero : (n : Nat) → Bits n
  | 0 => ()
  | n+1 => (false,zero n)

def delta : (n : Nat) → Bits n → Bits n → Bits n
  | 0, _, _ => ()
  | n+1, x, y =>
    let a : Bool × Bits n := x
    let b : Bool × Bits n := y
    (a.1 ^^ b.1, delta n a.2 b.2)

theorem delta_zero {n : Nat} (x y : Bits n) : delta n x y = zero n ↔ x = y := by
  induction n with
  | zero => exact iff_of_true rfl (Subsingleton.elim (α := Unit) _ _)
  | succ n ih =>
    change Bool × Bits n at x y
    obtain ⟨b,x⟩ := x
    obtain ⟨c,y⟩ := y
    change ((b ^^ c,delta n x y) : Bool × Bits n) = (false,zero n) ↔
      ((b,x) : Bool × Bits n) = (c,y)
    cases b <;> cases c <;> simp [ih]

theorem dot_zero (n : Nat) (x : Bits n) : dot n (zero n) x = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zero,dot,ih]

theorem dot_right_zero (n : Nat) (x : Bits n) : dot n x (zero n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zero,dot,ih]

theorem parity_step (a b c x y : Bool) :
    ((a && (b ^^ c)) ^^ (x ^^ y)) = (((a && b) ^^ x) ^^ ((a && c) ^^ y)) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> rfl

theorem dot_delta (n : Nat) (m x y : Bits n) :
    dot n m (delta n x y) = (dot n m x ^^ dot n m y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot,delta,ih]
    exact parity_step _ _ _ _ _

theorem dot_iff (n : Nat) (m x y : Bits n) :
    dot n m (delta n x y) = false ↔ dot n m x = dot n m y := by
  rw [dot_delta]
  cases dot n m x <;> cases dot n m y <;> decide

theorem sketch_zero (n k : Nat) (r : Rows n k) : sketch n k r (zero n) = zero k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sketch,zero,dot_right_zero,ih]

theorem sketch_delta (n k : Nat) (r : Rows n k) (x y : Bits n) :
    sketch n k r (delta n x y) = zero k ↔ sketch n k r x = sketch n k r y := by
  induction k with
  | zero => exact iff_of_true rfl rfl
  | succ k ih =>
    change Bits n × Rows n k at r
    rcases r with ⟨m,r⟩
    change ((dot n m (delta n x y),sketch n k r (delta n x y)) : Bool × Bits k) =
        (false,zero k) ↔
      ((dot n m x,sketch n k r x) : Bool × Bits k) = (dot n m y,sketch n k r y)
    rw [Prod.mk.injEq,Prod.mk.injEq,dot_iff,ih]

def differences (n : Nat) (suite : List (Bits n × Bits n)) : List (Bits n) :=
  suite.map fun p => delta n p.1 p.2

def Clean (n : Nat) (xs : List (Bits n)) := ∀ x, x ∈ xs → x ≠ zero n

theorem clean_differences (n : Nat) (suite : List (Bits n × Bits n))
    (diff : ∀ p, p ∈ suite → p.1 ≠ p.2) : Clean n (differences n suite) := by
  intro d mem eq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact diff _ hp ((delta_zero _ _).mp eq)

end Delegation.Fingerprint
