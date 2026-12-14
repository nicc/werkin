import Delegation.Batch

/-!
For two workers a batch of n compulsory tasks is specified by a point
in [0,n]. For any encoder into c messages, some cell spans at least
floor(n/c). Consecutive intervals attain the bound. The report can
observe the full ordered assignment log, not just the histogram.
-/
namespace Delegation.Span
open Pareto Linear Batch Settlement

variable {n c f : Nat} {W : Type}

theorem collision (g : Fin (c+1) → Fin c) : ∃ i j, i.val < j.val ∧ g i = g j := by
  apply Classical.byContradiction
  intro no
  have ne : ((List.finRange _).map g).Nodup := by
    apply List.pairwise_map.mpr
    apply (Counting.distinct_fin _).imp
    intro i j diff eq
    have d : i.val ≠ j.val := fun h => diff (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne d with lt|lt
    · exact no ⟨i,j,lt,eq⟩
    · exact no ⟨j,i,lt,eq.symm⟩
  have small := Counting.pair_ne_bound ne
  simp at small
  omega

theorem wide (g : Fin (n+1) → Fin c) :
    ∃ i j, i.val + n/c ≤ j.val ∧ g i = g j := by
  let p := fun i : Fin (c+1) =>
    (⟨i.val*(n/c),by
      have le := Nat.mul_le_mul_right (n/c) (Nat.le_of_lt_succ i.isLt)
      have upper := Nat.div_mul_le_self n c
      rw [Nat.mul_comm] at upper
      omega⟩ : Fin (n+1))
  obtain ⟨i,j,lt,same⟩ := collision (g ∘ p)
  have sep := Nat.mul_le_mul_right (n/c) lt
  rw [Nat.succ_mul] at sep
  exact ⟨p i,p j,sep,same⟩

def pair (u v : Nat) : Cost 2 := fun i => if i = 0 then u else v
theorem sum (x : Cost 2) : mass x = x 0 + x 1 := by
  have eq : List.finRange 2 = [0,1] := by decide
  simp [mass,Load.total,eq]

theorem add (a b : Nat) : mass (pair a b) = a+b := by simp [sum,pair]

def event (i : Fin (n+1)) : Events 1 n :=
  ⟨List.replicate i.val 0 ++ List.replicate (n-i.val) 1,by simp; omega⟩

theorem left (i : Fin (n+1)) : cost (event i) 0 = i.val := by
  have row (a b : Nat) :
      tally (List.replicate a (0 : Fin 2) ++ List.replicate b 1) 0 = a := by
    induction a with
    | zero =>
      induction b with
      | zero => rfl
      | succ b ih =>
        simp only [List.replicate_zero,List.nil_append] at *
        rw [List.replicate_succ,tally]
        simpa [Balances.plus,focus] using ih
    | succ a ih =>
      rw [List.replicate_succ,List.cons_append,tally]
      simp [Balances.plus,focus,ih,Nat.add_comm]
  exact row _ _

theorem right (i : Fin (n+1)) : cost (event i) 1 = n-i.val := by
  have h := length (event i)
  rw [sum,left] at h
  omega

def batch (n c f : Nat) : Job 2 (Events 1 n) (Events 1 n → Fin c) (Fin c) where
  credit := spread _ n
  flexible := f
  charge _ := cost
  report h := h

theorem lower (n c f : Nat) : Lower (batch n c f) (n + n/c) := by
  intro h
  obtain ⟨i,j,sep,eq⟩ := wide (fun i => h (event i))
  refine ⟨event i,pair j.val (n-i.val),?_,?_⟩
  · rw [add]; omega
  intro a
  have cases : a = 0 ∨ a = 1 := by omega
  rcases cases with rfl|rfl
  · exact ⟨event j,eq.symm,Nat.le_of_eq (left j).symm⟩
  · exact ⟨event i,rfl,Nat.le_of_eq (right i).symm⟩

def tag (pos : 0 < c) (w : Events 1 n) : Fin c :=
  ⟨cost w 0 / (n/c+1),by
    have h := length w
    rw [sum] at h
    have up := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (n/c))
    rw [Nat.mul_comm] at up
    rw [Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)]
    exact Nat.lt_of_le_of_lt (Nat.le.intro h) up⟩

def lo (n : Nat) (z : Fin c) := z.val * (n/c+1)
def box (n : Nat) (z : Fin c) := pair (min n (lo n z + n/c)) (n - lo n z)

theorem upper (n f : Nat) (pos : 0 < c) :
    Upper (batch n c f) (tag pos) (box n) (n + n/c) := by
  constructor
  · intro z
    constructor
    · intro i
      simp only [batch,spread,box,pair]
      split <;> omega
    · rw [box,add]; generalize n / c = q; omega
  intro w i
  have eq := length w
  rw [sum] at eq
  have low : lo n (tag pos w) ≤ cost w 0 := Nat.div_mul_le_self _ _
  have high : cost w 0 < (cost w 0 / (n/c+1) + 1) * (n/c+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at high
  change cost w 0 < lo n (tag pos w) + (n/c+1) at high
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl|rfl <;> simp [batch,box,pair] <;> omega

theorem sharp (n f : Nat) (pos : 0 < c) : Sharp (batch n c f) (n+n/c) :=
  ⟨lower _ _ _,tag pos,box n,upper _ _ pos⟩

theorem stock (n f : Nat) (pos : 0 < c) (h : Nat) (x : Cost 2) :
    Possible (batch n c f) h x ↔ h * (f + n/c - n) ≤ mass x := by
  rw [Settlement.exact _ (sharp _ _ pos),sum (batch n c f).credit]
  change h * (f + (n+n/c) - (n+n)) ≤ _ ↔ _
  rw [show f + (n+n/c) - (n+n) = f + n/c - n by omega]

theorem rate (n f : Nat) (pos : 0 < c) (x : Cost 2) :
    Lasts (batch n c f) x ↔ f + n/c ≤ n := by
  rw [threshold _ (sharp _ _ pos),sum (batch n c f).credit]
  change f + (n + n/c) ≤ n+n ↔ _
  omega

end Delegation.Span
