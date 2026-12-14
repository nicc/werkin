import Delegation.Bits

/-! Total encoders, with explicit theorems on the intended ranges. -/
namespace Delegation.Bits

def peek : (n : Nat) → Bits n → Nat → Bool
  | 0, _, _ => false
  | _+1, (b,_), 0 => b
  | n+1, (_,xs), i+1 => peek n xs i

def tab : (n : Nat) → (Nat → Bool) → Bits n
  | 0, _ => ()
  | n+1, f => (f 0,tab n (fun i => f (i+1)))

theorem peek_tab (n : Nat) (f : Nat → Bool) {i : Nat} (lt : i < n) :
    peek n (tab n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (fun j => f (j+1)) (by omega : i < n)

theorem ext {n : Nat} {x y : Bits n} (h : ∀ i, i < n → peek n x i = peek n y i) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    change Bool × Bits n at x y
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    exact Prod.ext (h 0 (by omega)) (ih (fun i hi => h (i+1) (by omega)))

theorem tab_peek (n : Nat) (x : Bits n) : tab n (peek n x) = x :=
  ext (fun _ h => peek_tab _ _ h)

def code : (n : Nat) → Nat → Bits n
  | 0, _ => ()
  | n+1, k =>
    if k < 2^n then (false,code n k) else (true,code n (k-2^n))

def value : (n : Nat) → Bits n → Nat
  | 0, _ => 0
  | n+1, (false,x) => value n x
  | n+1, (true,x) => 2^n + value n x

theorem value_code (n : Nat) {k : Nat} (lt : k < 2^n) :
    value n (code n k) = k := by
  induction n generalizing k with
  | zero => change k < 1 at lt; change 0 = k; omega
  | succ n ih =>
    rw [Nat.pow_succ] at lt
    rw [code]
    split
    · rw [value,ih (by omega)]
    · rw [value,ih (by omega)]
      omega

theorem value_lt (n : Nat) (x : Bits n) : value n x < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    change Bool × Bits n at x
    rcases x with ⟨b,x⟩
    have := ih x
    cases b <;> rw [value,Nat.pow_succ] <;> omega

theorem code_value (n : Nat) (x : Bits n) : code n (value n x) = x := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    change Bool × Bits n at x
    rcases x with ⟨b,x⟩
    have := value_lt n x
    cases b
    · rw [value,code,if_pos this,ih]
    · rw [value,code,if_neg (by omega),Nat.add_sub_cancel_left,ih]

def encodeTable (b c : Nat) (f : Bits b → Bits c) : Bits (2^b*c) :=
  tab _ (fun j => peek c (f (code b (j/c))) (j%c))

theorem table_injective {b c : Nat} {f g : Bits b → Bits c}
    (eq : encodeTable b c f = encodeTable b c g) : f = g := by
  funext u
  apply ext
  intro i hi
  have pos : 0 < c := by omega
  let k := value b u
  have hk : k < 2^b := value_lt _ _
  have upper : c*k+i < 2^b*c := by
    have l : (k+1)*c ≤ 2^b*c := Nat.mul_le_mul_right c hk
    rw [Nat.succ_mul,Nat.mul_comm k c] at l
    omega
  have same := congrArg (fun v => peek _ v (c*k+i)) eq
  simp only [encodeTable,peek_tab _ _ upper,Nat.mul_add_div pos,Nat.div_eq_of_lt hi,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,k,code_value] at same
  exact same

end Delegation.Bits
