import Delegation.Sensitivity
import Delegation.Pascal

namespace Delegation.Interaction
open Fingerprint

def vote (n k : Nat) : Test n := fun x => decide (k ≤ Bits.weight n x)

theorem contrast_count (n : Nat) (p : Test n) :
    contrast n p = (tally n p (alternate n 1 0) : Int) - tally n p (alternate n 0 1) := by
  have h := alternate_offset (a := 1) (b := 0) (c := 0) (d := 1) (by decide) n
  rw [response h]
  simp

theorem always (n : Nat) : contrast (n+1) (vote (n+1) 0) = 0 := by
  have eq : vote (n+1) 0 = fun _ => true := by funext x; simp [vote]
  rw [eq,contrast]
  exact Int.sub_self _

def signed : Nat → Int → Int
  | 0, z => z
  | k+1, z => -(signed k z)

theorem signed_add (k : Nat) (x y : Int) : signed k (x+y) = signed k x + signed k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [signed,signed,signed,ih]; omega

theorem signed_abs (k : Nat) (z : Int) : (signed k z).natAbs = z.natAbs := by
  induction k with
  | zero => rfl
  | succ k ih => rw [signed,Int.natAbs_neg,ih]

theorem signed_zero (k : Nat) : signed k 0 = 0 :=
  Int.natAbs_eq_zero.mp (signed_abs _ _)

theorem split_vote (n k : Nat) : contrast (n+1) (vote (n+1) (k+1)) =
    contrast n (vote n (k+1)) - contrast n (vote n k) := by
  have l : side (vote (n+1) (k+1)) false = vote n (k+1) := rfl
  have r : side (vote (n+1) (k+1)) true = vote n k := by
    funext x
    simp [side,vote,Bits.weight]
  rw [contrast,l,r]

theorem vote_formula (n k : Nat) :
    contrast (n+1) (vote (n+1) (k+1)) = signed (k+1) (choose n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [split_vote,choose,Int.natCast_zero,signed_zero]
      simp [contrast,vote,Bits.weight]
  | succ n ih =>
    rw [split_vote,ih]
    cases k with
    | zero => rw [always,choose,choose,Int.sub_zero]
    | succ k =>
      rw [ih,choose.eq_3,Int.natCast_add,signed_add]
      simp only [signed]
      omega

/-- Exact largest undetectable quorum discrepancy between tables of
size H. There are n+1 Boolean signals and the threshold is k+1. -/
theorem vote_gap (n k H : Nat) :
    maximum H (vote (n+1) (k+1)) = H/2^n * choose n k := by
  rw [maximum,vote_formula,signed_abs,Int.natAbs_ofNat]

theorem voting_example :
    maximum 10000 (vote 3 2) = 5000 ∧
    maximum 10000 (vote 3 3) = 2500 ∧
    maximum 10000 (vote 10 5) = 2394 ∧
    maximum 10000 (vote 10 10) = 19 := by
  rw [vote_gap 2 1,vote_gap 2 2,vote_gap 9 4,vote_gap 9 9]
  decide

/-- Every pair histogram agrees yet one majority outcome occurs 75%
of the time in one table and 25% in the other. -/
theorem majority :
    let f := alternate 3 1 0
    let g := alternate 3 0 1
    sum 3 f = 4 ∧ sum 3 g = 4 ∧ Agree 3 f g ∧
      tally 3 (vote 3 2) f = 3 ∧ tally 3 (vote 3 2) g = 1 := by
  exact ⟨by decide,by decide,invisible (alternate_offset (by decide : 1+0=0+1) 3),
    by decide,by decide⟩

end Delegation.Interaction
