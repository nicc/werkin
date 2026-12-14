import Delegation.Load

/-! Finite integer accounting. Numerical probabilities can be represented
by multiplicities, keeping every check in the kernel. -/
namespace Delegation.Sums
open Load

variable {X Y : Type}

theorem congr {xs : List X} {f g : X → Nat} (h : ∀ x, x ∈ xs → f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (mono (fun x hx => Nat.le_of_eq (h x hx)))
    (mono (fun x hx => Nat.le_of_eq (h x hx).symm))

theorem constant (xs : List X) (c : Nat) : total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    change c + total xs _ = _
    rw [ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem add (xs : List X) (f g : X → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

theorem left (xs : List X) (a : Nat) (f : X → Nat) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => exact (Nat.mul_zero _).symm
  | cons x xs ih =>
    change a * f x + total xs _ = a * (f x + total xs _)
    rw [ih,Nat.mul_add]

theorem right (xs : List X) (f : X → Nat) (a : Nat) :
    total xs (fun i => f i * a) = total xs f * a := by
  rw [Nat.mul_comm,← left]
  exact congr (fun _ _ => Nat.mul_comm _ _)

theorem pair_sum (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => simpa [total] using (constant ys 0).symm
  | cons x xs ih =>
    change total ys (f x) + total xs _ = total ys (fun j => f x j + total xs _)
    rw [ih,add]

theorem item {xs : List X} {x : X} (f : X → Nat) (h : x ∈ xs) : f x ≤ total xs f := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change _ ≤ f y + total ys f
    rcases List.mem_cons.mp h with rfl|e
    · omega
    · have := ih e; omega

theorem spike [DecidableEq X] {i : X} {xs : List X} (distinct : xs.Nodup)
    (here : i ∈ xs) (f : X → Nat) :
    total xs (fun j => if i = j then f j else 0) = f i := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨notIn,clean⟩ := List.nodup_cons.mp distinct
    change (if i = y then f y else 0) + total ys _ = _
    by_cases eq : i = y
    · subst y
      have zero : total ys (fun j => if i = j then f j else 0) = total ys (fun _ => 0) :=
        congr (fun j h => if_neg (fun (e : i = j) => notIn (e ▸ h)))
      rw [zero,constant,if_pos rfl,Nat.mul_zero,Nat.add_zero]
    · rw [if_neg eq,ih clean ((List.mem_cons.mp here).resolve_left eq),Nat.zero_add]

theorem append (xs ys : List X) (f : X → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change f x + total (xs ++ ys) f = f x + total xs f + total ys f
    rw [ih,Nat.add_assoc]

theorem perm {xs ys : List X} (eq : xs.Perm ys) (f : X → Nat) :
    total xs f = total ys f := by
  induction eq with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap a b xs => exact Nat.add_left_comm _ _ _
  | trans _ _ h i => exact h.trans i

end Delegation.Sums
