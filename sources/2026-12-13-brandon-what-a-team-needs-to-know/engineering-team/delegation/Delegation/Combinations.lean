import Delegation.Pascal
import Delegation.Codebook

/-!
Lexicographic ranking and inverse on fixed-weight words. Neither
direction has to enumerate an exponentially long list of words.
-/
namespace Delegation.Combinations
open Bits

def rank : (n k : Nat) → Bits n → Nat
  | 0,_,_ => 0
  | n+1,k,(false,x) => rank n k x
  | n+1,k,(true,x) => fastChoose n k + rank n (k-1) x

def word : (n k : Nat) → Nat → Bits n
  | 0,_,_ => ()
  | n+1,k,i =>
    if i < fastChoose n k then (false,word n k i)
    else (true,word n (k-1) (i - fastChoose n k))

theorem properties {n k : Nat} {x : Bits n} (inLayer : weight n x = k) :
    rank n k x < choose n k ∧ word n k (rank n k x) = x := by
  subst k
  induction n with
  | zero =>
    change Unit at x
    cases x
    exact ⟨by decide,rfl⟩
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨h,x⟩ := x
    have ⟨bound,inv⟩ := ih (x := x)
    cases h
    · simp only [weight,rank,word,fastChoose_eq,if_pos bound,inv,Prod.mk.injEq,and_self]
      have inc : choose n (weight n x) ≤ choose (n+1) (weight n x) := by
        cases weight n x with
        | zero => simp [choose]
        | succ j => rw [choose.eq_3]; omega
      exact ⟨Nat.lt_of_lt_of_le bound inc,trivial⟩
    · simp only [weight,rank,Nat.add_sub_cancel,word,fastChoose_eq,choose.eq_3]
      constructor
      · omega
      · rw [if_neg (by omega),Nat.add_sub_cancel_left,inv]

theorem injective {n k : Nat} {x y : Bits n}
    (lx : weight n x = k) (ly : weight n y = k) (e : rank n k x = rank n k y) : x = y :=
  (properties lx).2.symm.trans ((congrArg (word n k) e).trans (properties ly).2)

def pack (n k b : Nat) (x : Bits n) := code b (rank n k x)
def read (n k b : Nat) (a : Bits b) := word n k (value b a)

theorem roundtrip {n k b : Nat} (room : choose n k ≤ 2^b)
    {x : Bits n} (lx : weight n x = k) : read n k b (pack n k b x) = x := by
  have ⟨small,inv⟩ := properties lx
  rw [read,pack,value_code b (Nat.lt_of_lt_of_le small room),inv]

theorem converse {n k b : Nat} (f : Bits n → Bits b)
    (separate : ∀ x y, weight n x = k → weight n y = k → f x = f y → x = y) :
    choose n k ≤ 2^b := by
  have clean : (layer n k).Nodup := List.Pairwise.filter _ (distinct n)
  have neq : (layer n k).Pairwise (fun x y => f x ≠ f y) := by
    apply clean.imp_of_mem
    exact fun {x y} mx my ne eq =>
      ne (separate x y ((layer_mem _).mp mx) ((layer_mem _).mp my) eq)
  have := injection_bound f neq
  rwa [layer_size] at this

end Delegation.Combinations
