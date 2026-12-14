import Delegation.Equality

/-! Classical public-coin equality, by exact counting. A fresh random row
gives a single bit of evidence. Conditioning is on a fixed input pair,
chosen independently of the public rows. The rows are free shared context.
This is an abstract diagnostic protocol, not a collision-resistant digest. -/
namespace Delegation.Fingerprint

def dot : (n : Nat) → Bits n → Bits n → Bool
  | 0, _, _ => false
  | n+1, mask, x =>
    let m : Bool × Bits n := mask
    let a : Bool × Bits n := x
    (m.1 && a.1) ^^ dot n m.2 a.2

/-- Sum over each n-bit word exactly once. -/
def sum : (n : Nat) → (Bits n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => sum n (fun u => f (false,u)) + sum n (fun u => f (true,u))

theorem sum_congr {n : Nat} {f g : Bits n → Nat} (h : ∀ x, f x = g x) :
    sum n f = sum n g := by
  rw [funext h]

theorem sum_const (n c : Nat) : sum n (fun _ => c) = 2^n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum,ih,Nat.pow_succ,Nat.mul_two,Nat.add_mul]

theorem sum_add (n : Nat) (f g : Bits n → Nat) :
    sum n (fun x => f x + g x) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun x => f (false,x)) (fun x => g (false,x)),
        ih (fun x => f (true,x)) (fun x => g (true,x))]
    omega

theorem sum_mul (n : Nat) (f : Bits n → Nat) (c : Nat) :
    sum n (fun x => f x * c) = sum n f * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun x => f (false,x)),ih (fun x => f (true,x)),Nat.add_mul]

def indicator (x y : Bool) : Nat := if x = y then 1 else 0

theorem split_bit {a b : Bool} (ne : a ≠ b) (s t : Bool) :
    indicator s t + indicator (a ^^ s) (b ^^ t) = 1 := by
  cases a <;> cases b <;> cases s <;> cases t <;> simp_all [indicator]

theorem same_bit (a s t : Bool) :
    indicator (a ^^ s) (a ^^ t) = indicator s t := by
  cases a <;> cases s <;> cases t <;> rfl

def agreeing (n : Nat) (x y : Bits n) : Nat :=
  sum n fun m => indicator (dot n m x) (dot n m y)

/-- For any distinct inputs, exactly half of all rows miss the mismatch. -/
theorem half (n : Nat) (x y : Bits n) (ne : x ≠ y) : 2 * agreeing n x y = 2^n := by
  induction n with
  | zero => exact (ne (Subsingleton.elim (α := Unit) _ _)).elim
  | succ n ih =>
    change Bool × Bits n at x y
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    simp only [agreeing,sum,dot,Bool.false_and,Bool.false_xor,Bool.true_and]
    by_cases e : a = b
    · subst b
      have h := ih x y (fun eq => ne (congrArg (fun z => (a,z)) eq))
      unfold agreeing at h
      simp only [same_bit]
      rw [Nat.pow_succ]
      omega
    · rw [← sum_add]
      have val : (fun m => indicator (dot n m x) (dot n m y) +
           indicator (a ^^ dot n m x) (b ^^ dot n m y)) = (fun _ => 1) :=
        funext fun m => split_bit e _ _
      rw [val,sum_const,Nat.pow_succ]
      omega

def Rows (n : Nat) : Nat → Type
  | 0 => Unit
  | k+1 => Bits n × Rows n k

def sketch (n : Nat) : (k : Nat) → Rows n k → Bits n → Bits k
  | 0, _, _ => ()
  | k+1, rows, x =>
    let r : Bits n × Rows n k := rows
    (dot n r.1 x, sketch n k r.2 x)

def trials (n : Nat) : (k : Nat) → (Rows n k → Nat) → Nat
  | 0, f => f ()
  | k+1, f => sum n fun m => trials n k fun r => f (m,r)

theorem samples (n k c : Nat) : trials n k (fun _ => c) = (2^n)^k * c := by
  induction k with
  | zero => simp [trials]
  | succ k ih =>
    simp only [trials,ih,sum_const]
    rw [Nat.pow_succ]; simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

def misses (n k : Nat) (x y : Bits n) : Nat :=
  trials n k fun r => if sketch n k r x = sketch n k r y then 1 else 0

theorem product (n k : Nat) (x y : Bits n) :
    misses n (k+1) x y = agreeing n x y * misses n k x y := by
  change sum n _ = sum n _ * _
  rw [← sum_mul]
  apply sum_congr
  intro m
  change (trials n k (fun r =>
    if ((dot n m x,sketch n k r x) : Bool × Bits k) = (dot n m y,sketch n k r y)
    then 1 else 0)) = indicator (dot n m x) (dot n m y) * misses n k x y
  by_cases h : dot n m x = dot n m y
  · simp [Prod.mk.injEq,h,indicator,misses]
  · simp [Prod.mk.injEq,h,indicator,samples]

theorem miss_rate (n k : Nat) (x y : Bits n) (ne : x ≠ y) :
    2^k * misses n k x y = (2^n)^k := by
  induction k with
  | zero =>
    change 2^0 * (if (() : Unit) = () then 1 else 0) = _
    simp
  | succ k ih =>
    rw [product,Nat.pow_succ,Nat.pow_succ (2^n),← ih,← half n x y ne]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- One bit computed k times from the same evidence has exactly the same
miss rate as one bit, for every positive repetition count. -/
def repeatRows (n : Nat) (m : Bits n) : (k : Nat) → Rows n k
  | 0 => ()
  | k+1 => (m,repeatRows n m k)

theorem repeat_iff (n k : Nat) (m x y : Bits n) :
    sketch n (k+1) (repeatRows n m (k+1)) x =
    sketch n (k+1) (repeatRows n m (k+1)) y ↔ dot n m x = dot n m y := by
  induction k with
  | zero =>
    change ((dot n m x, ()) : Bool × Unit) = (dot n m y, ()) ↔ _
    simp
  | succ k ih =>
    change ((dot n m x, sketch n (k+1) (repeatRows n m (k+1)) x) : Bool × Bits (k+1)) =
        (dot n m y, sketch n (k+1) (repeatRows n m (k+1)) y) ↔ _
    rw [Prod.mk.injEq,ih,and_self]

end Delegation.Fingerprint
