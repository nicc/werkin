import Std

/-!
Aligned request windows, with no independence assumption. A row is
one Boolean signal sampled at positions [0,H). Slots outside that window
do not affect any of the finite measurements below.
-/
namespace Delegation.Window

abbrev Row := Nat → Bool

def bit (v : Bool) := if v then 1 else 0

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

def count (n : Nat) (x : Row) := total n (fun i => bit (x i))

theorem total_congr {n : Nat} {f g : Nat → Nat} (eq : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,eq n (by omega),ih (fun i hi => eq i (by omega))]

theorem total_mono {n : Nat} {f g : Nat → Nat} (le : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (ih (fun i hi => le i (by omega))) (le n (by omega))

theorem total_const (n k : Nat) : total n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih]
    omega

theorem total_mul (n k : Nat) (f : Nat → Nat) :
    total n (fun i => k*f i) = k * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Nat.mul_add]

theorem append (n m : Nat) (f : Nat → Nat) :
    total (n+m) f = total n f + total m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [Nat.add_succ,total,ih,total]
    omega

theorem count_append (n m : Nat) (x : Row) :
    count (n+m) x = count n x + count m (fun i => x (n+i)) := append n m _

theorem count_le (n : Nat) (x : Row) : count n x ≤ n := by
  have le : count n x ≤ total n (fun _ => 1) :=
    total_mono (by intro i _; unfold bit; split <;> decide)
  simpa [total_const] using le

theorem count_congr {n : Nat} {x y : Row} (eq : ∀ i, i < n → x i = y i) :
    count n x = count n y :=
  total_congr (fun i hi => congrArg bit (eq i hi))

theorem count_prefix (n k : Nat) : count n (fun i => decide (i < k)) = min n k := by
  unfold count
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases lt : n < k <;> simp [bit,lt] <;> omega

theorem count_flip (n : Nat) (x : Row) : count n (fun i => !x i) = n - count n x := by
  have all : count n (fun i => !x i) + count n x = n := by
    unfold count
    rw [← total_add]
    have eq : (fun i => bit (!x i) + bit (x i)) = (fun _ => 1) := by
      funext i
      cases h : x i <;> rfl
    rw [eq,total_const,Nat.mul_one]
  omega

theorem count_mask (n : Nat) (x y : Row) :
    count n (fun i => x i && y i) ≤ min (count n x) (count n y) := by
  rw [Nat.le_min]; constructor
  · apply total_mono
    intro i _
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy,bit]
  · apply total_mono
    intro i _
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy,bit]

def depth : List Row → Nat → Nat
  | [], _ => 0
  | x::xs, i => bit (x i) + depth xs i

def margins (n : Nat) (xs : List Row) := xs.map (count n)
def quorum (k : Nat) (xs : List Row) : Row := fun i => decide (k ≤ depth xs i)
def misses (n k : Nat) (xs : List Row) := count n (quorum k xs)

theorem depth_complement (xs : List Row) (i : Nat) :
    depth (xs.map (fun x j => !x j)) i + depth xs i = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,depth,List.length_cons]
    cases h : x i <;> simp [bit] <;> omega

theorem quorum_flip {k : Nat} (xs : List Row) :
    quorum (xs.length+1-k) (xs.map (fun x j => !x j)) = (fun j => !quorum k xs j) := by
  funext j
  have eq := depth_complement xs j
  unfold quorum
  have iff : xs.length+1-k ≤ depth (xs.map (fun x j => !x j)) j ↔ ¬k ≤ depth xs j := by omega
  by_cases pass : k ≤ depth xs j <;> simp [iff,pass]

def credits (m : Nat) : List Nat → Nat
  | [] => 0
  | b::bs => min m b + credits m bs

/-- A service can contribute at most once to each target column. -/
theorem masked_credits (n : Nat) (xs : List Row) (target : Row) :
    total n (fun i => bit (target i) * depth xs i) ≤ credits (count n target) (margins n xs) := by
  induction xs with
  | nil => simp [depth,total_const,margins,credits]
  | cons x xs ih =>
    have decomp : (fun i => bit (target i) * depth (x::xs) i) =
        (fun i => bit (target i && x i) + bit (target i) * depth xs i) := by
      funext i
      cases t : target i <;> cases h : x i <;> simp [depth,bit,h,t]
    rw [decomp,total_add]
    exact Nat.add_le_add (count_mask n target x) ih

theorem demand (n k : Nat) (xs : List Row) :
    k * misses n k xs ≤ credits (misses n k xs) (margins n xs) := by
  apply Nat.le_trans _ (masked_credits n xs (quorum k xs))
  unfold misses count
  rw [← total_mul]
  apply total_mono
  intro i _
  by_cases h : k ≤ depth xs i <;> simp [quorum,bit,h]

end Delegation.Window
