import Delegation.Counting

/-! A finite binary cube with a transparent structural recursion principle. -/
namespace Delegation

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

namespace Bits

instance bitsEq : ∀ n, DecidableEq (Bits n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    let _ := bitsEq n
    inferInstanceAs (DecidableEq (Bool × Bits n))

def all : (n : Nat) → List (Bits n)
  | 0 => [()]
  | n+1 => (all n).map (false, ·) ++ (all n).map (true, ·)

theorem size (n : Nat) : (all n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [all,ih,Nat.pow_succ,Nat.mul_two]

theorem complete {n : Nat} (x : Bits n) : x ∈ all n := by
  induction n with
  | zero =>
    change x ∈ [()]
    exact List.mem_singleton.mpr (Subsingleton.elim (α := Unit) x ())
  | succ n ih =>
    change Bool × Bits n at x
    rcases x with ⟨b,t⟩
    rw [all,List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨t,ih _,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨t,ih _,rfl⟩)

theorem distinct (n : Nat) : (all n).Nodup := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    rw [all]
    apply List.pairwise_append.mpr
    constructor
    · exact List.Pairwise.map _ (fun a b ne e => ne (Prod.mk.inj e).2) ih
    constructor
    · exact List.Pairwise.map _ (fun a b ne e => ne (Prod.mk.inj e).2) ih
    · intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      exact fun e => Bool.false_ne_true (Prod.mk.inj e).1

/-- Counting bound for a lossless code, including non-computable encoders. -/
theorem injection_bound {X : Type} {xs : List X} {n : Nat} (f : X → Bits n)
    (inj : xs.Pairwise (fun x y => f x ≠ f y)) : xs.length ≤ 2^n := by
  induction n generalizing xs with
  | zero =>
    have one := Counting.same_label () (xs := xs)
    apply one
    apply inj.imp
    intro a b ne _
    exact ne (Subsingleton.elim (α := Unit) _ _)
  | succ n ih =>
    let hd : X → Bool := fun x => (f x : Bool × Bits n).1
    let tl : X → Bits n := fun x => (f x : Bool × Bits n).2
    have branch (b : Bool) : (xs.filter (fun x => hd x == b)).length ≤ 2^n := by
      apply ih tl
      apply (List.Pairwise.filter _ inj).imp_of_mem
      intro a c ma mc ne eq
      have ha : hd a = b := beq_iff_eq.mp (List.mem_filter.mp ma).2
      have hc : hd c = b := beq_iff_eq.mp (List.mem_filter.mp mc).2
      exact ne (Prod.ext (ha.trans hc.symm) eq)
    have no := branch false
    have yes := branch true
    simp at no yes
    change (xs.filter hd).length ≤ 2^n at yes
    have := Counting.split_length hd xs
    rw [Nat.pow_succ]
    omega

end Bits
end Delegation
