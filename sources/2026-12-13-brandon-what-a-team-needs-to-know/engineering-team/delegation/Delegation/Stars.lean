import Delegation.Combinations
import Delegation.Balances

/-!
Explicit stars-and-bars coding of a vector of counts. Zero bits are
work, one bits separate accounts. The fixed-weight enumerative code
used by the rolling monitor can be reused without a table of vectors.
-/
namespace Delegation.Stars
open Bits Pareto Linear Balances

variable {k n b : Nat}

def cons (x : Nat) (v : Cost k) : Cost (k+1) := Fin.cases x v
def tail (v : Cost (k+1)) : Cost k := fun i => v i.succ

theorem tail_cons (x : Nat) (v : Cost k) : tail (cons x v) = v := by
  funext i; simp [tail,cons]

theorem split (v : Cost (k+1)) : cons (v 0) (tail v) = v := by
  funext i
  induction i using Fin.cases <;> simp [cons,tail]

theorem sum (v : Cost (k+1)) : mass v = v 0 + mass (tail v) := by
  simp [mass,Load.total,List.finRange_succ,tail,Function.comp_def]
  rfl

theorem cons_sum (x : Nat) (v : Cost k) : mass (cons x v) = x + mass v := by
  rw [sum]
  rw [tail_cons]
  simp [cons]

def inc (v : Cost (k+1)) := cons (v 0+1) (tail v)
def dec (v : Cost (k+1)) := cons (v 0-1) (tail v)

theorem inc_sum (v : Cost (k+1)) : mass (inc v) = mass v + 1 := by
  rw [inc,cons_sum,sum v]; omega

theorem inc_dec {v : Cost (k+1)} (pos : v 0 ≠ 0) : inc (dec v) = v := by
  have eq : v 0 - 1 + 1 = v 0 := by omega
  simpa [inc,dec,cons,tail,eq] using split v

theorem dec_inc (v : Cost (k+1)) : dec (inc v) = v := by
  simpa [inc,dec,cons,tail] using split v

def counts : (n k : Nat) → Bits n → Cost (k+1)
  | 0,k,_ => zero (k+1)
  | n+1,k,(false,x) => inc (counts n k x)
  | _+1,0,(true,_) => zero 1
  | n+1,k+1,(true,x) => cons 0 (counts n k x)

def string : (n k : Nat) → Cost (k+1) → Bits n
  | 0,_,_ => ()
  | n+1,0,v => (false,string n 0 (dec v))
  | n+1,k+1,v =>
    if v 0 = 0 then (true,string n k (tail v)) else (false,string n (k+1) (dec v))

theorem unpacked {v : Cost (k+1)} (size : mass v + k = n) :
    weight n (string n k v) = k ∧ counts n k (string n k v) = v := by
  induction n generalizing k with
  | zero =>
    have small : mass v = 0 := by omega
    refine ⟨by rw [weight]; omega,?_⟩
    funext i
    have h : v i ≤ mass v := Sums.item v (Counting.all_fin i)
    change 0 = v i
    omega
  | succ n ih =>
    by_cases pos : v 0 = 0
    · cases k with
      | zero =>
        rw [sum,pos] at size
        have e : mass (tail v) = 0 := by rfl
        omega
      | succ k =>
        have h : mass (tail v) + k = n := by rw [sum,pos] at size; omega
        obtain ⟨w,r⟩ := ih h
        rw [string,if_pos pos,weight,w,counts,r]
        exact ⟨rfl,(congrArg (cons · (tail v)) pos.symm).trans (split v)⟩
    · have h : mass (dec v) + k = n := by
        rw [dec,cons_sum]
        rw [sum] at size
        omega
      obtain ⟨w,r⟩ := ih h
      have eq : string (n+1) k v = (false,string n k (dec v)) := by
        cases k <;> simp [string,pos]
      rw [eq,weight,w,counts,r,inc_dec pos]
      exact ⟨rfl,rfl⟩

theorem packed {x : Bits n} (ok : weight n x = k) :
    mass (counts n k x) + k = n ∧ string n k (counts n k x) = x := by
  induction n generalizing k with
  | zero =>
    change Unit at x
    cases x
    have eq : k = 0 := ok.symm
    subst k
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨b,x⟩ := x
    cases b
    · rw [weight] at ok
      obtain ⟨h,eq⟩ := ih ok
      rw [counts,inc_sum]
      refine ⟨by omega,?_⟩
      have pos : inc (counts n k x) 0 ≠ 0 := by simp [inc,cons]
      cases k <;> simp [string,pos,dec_inc,eq]
    · rw [weight] at ok
      subst k
      obtain ⟨h,eq⟩ := ih (x := x) rfl
      rw [counts,cons_sum]
      refine ⟨by omega,?_⟩
      simp [string,tail_cons,eq,cons]

end Delegation.Stars
