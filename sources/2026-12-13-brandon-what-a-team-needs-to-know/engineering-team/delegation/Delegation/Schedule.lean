import Delegation.Framing

/-!
Dynamic programming for a finite number of jobs. Table entry i
describes the optimum for i fewer jobs than the current maximum.
The price function is a verified whole-bit counter.
-/
namespace Delegation.Frames
open Pareto Balances

abbrev Row := Nat × List Nat
def entry (xs : List Row) (i : Nat) : Row := xs[i]?.getD (0,[])
def append (k n : Nat) (r : Row) : Row := (price k n + r.1,n::r.2)

def offers (k limit n : Nat) (xs : List Row) :=
  (List.range (min limit (n+1))).map fun i => append k (i+1) (entry xs i)

def next (k limit n : Nat) (xs : List Row) : Row :=
  (Score.best (offers k limit n xs)).getD (0,[])

def table (k limit : Nat) : Nat → List Row
  | 0 => [(0,[])]
  | n+1 =>
    let xs := table k limit n
    next k limit n xs :: xs

def best (k limit jobs : Nat) := entry (table k limit jobs) 0
def Optimal (k limit jobs : Nat) (r : Row) :=
  Schedule limit jobs r.2 ∧ r.1 = total k r.2 ∧
  ∀ ns, Schedule limit jobs ns → r.1 ≤ total k ns

variable {k limit n jobs bits : Nat} {xs : List Row} {r : Row}

theorem extended {a : Nat} (ok : Optimal k limit (n-a) r) (pos : 0 < a)
    (small : a ≤ limit) (fit : a ≤ n) :
    Schedule limit n (append k a r).2 ∧ (append k a r).1 = total k (append k a r).2 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · change (a::r.2).sum = _
    rw [List.sum_cons,ok.1.1]; omega
  · intro i h
    rcases List.mem_cons.mp h with eq|mem
    · exact eq.symm ▸ (And.intro pos small)
    · exact ok.1.2 i mem
  · change price k a + r.1 = price k a + total k r.2
    rw [ok.2.1]

def Correct (k limit n : Nat) (xs : List Row) :=
  ∀ i, i ≤ n → Optimal k limit (n-i) (entry xs i)

theorem good (ok : Correct k limit n xs) (h : r ∈ offers k limit n xs) :
    Schedule limit (n+1) r.2 ∧ r.1 = total k r.2 := by
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
  have small := List.mem_range.mp mem
  exact extended (n := n+1) (a := i+1)
    (by rw [show n+1-(i+1) = n-i by omega]; exact ok i (by omega)) (by omega) (by omega) (by omega)

theorem first (ok : Correct k limit n xs) (pos : 0 < limit) :
    Optimal k limit (n+1) (next k limit n xs) := by
  have one : append k 1 (entry xs 0) ∈ offers k limit n xs :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
  obtain ⟨chosen,hit,_⟩ := Score.best_le one
  obtain ⟨member,least⟩ := Score.best_spec hit
  rw [next,hit,Option.getD_some]
  have ⟨layout,fee⟩ := good ok member
  refine ⟨layout,fee,?_⟩
  intro ns brief
  cases ns with
  | nil => have := brief.1; simp at this
  | cons a rest =>
    have bounds := brief.2 a List.mem_cons_self
    have sum := brief.1
    rw [List.sum_cons] at sum
    have row : append k a (entry xs (a-1)) ∈ offers k limit n xs :=
      List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel bounds.1]⟩
    have small := (ok (a-1) (by omega)).2.2 rest
      ⟨by omega,fun i hi => brief.2 i (List.mem_cons_of_mem _ hi)⟩
    exact Nat.le_trans (least _ row) (Nat.add_le_add_left small _)

theorem correct (k : Nat) (pos : 0 < limit) (n : Nat) : Correct k limit n (table k limit n) := by
  induction n with
  | zero =>
    intro i _
    have eq : i = 0 := by omega
    subst i
    exact ⟨⟨rfl,by intro j h; contradiction⟩,rfl,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [table]
    intro i le
    cases i with
    | zero => exact first ih pos
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih i (by omega)

theorem optimum (k : Nat) (pos : 0 < limit) (jobs : Nat) :
    Optimal k limit jobs (best k limit jobs) := correct k pos jobs 0 (Nat.zero_le _)

theorem whole (k : Nat) (pos : 0 < limit) (jobs bits : Nat) :
    Possible k limit jobs bits (zero _) ↔ (best k limit jobs).1 ≤ bits := by
  rw [exact]
  have ⟨layout,eq,least⟩ := optimum k pos jobs
  constructor
  · rintro ⟨ns,ok,le⟩
    exact Nat.le_trans (least ns ok) le
  · exact fun ok => ⟨_,layout,eq ▸ ok⟩

theorem build (k : Nat) (pos : 0 < limit) (jobs : Nat) (x : Cost (k+1)) :
    Handles (install k (best k limit jobs).2) limit jobs (best k limit jobs).1 x := by
  obtain ⟨layout,eq,_⟩ := optimum k pos jobs
  exact works layout (Nat.le_of_eq eq.symm) x

end Delegation.Frames
