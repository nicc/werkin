import Delegation.PublicTree

/-!
The matching one-bit protocol reads in order until the decision no
longer varies over the remaining positions. After that every message
is constant. It induces exactly the minimal rolling-state partition.
-/
namespace Delegation.Symmetric
open First Thresholds

def tail (x : Run) : Run := x ∘ Nat.succ

def snap : (n : Nat) → Run → Bits n
  | 0,_ => ()
  | n+1,x => (x 0,snap n (tail x))

theorem count (n : Nat) (x : Run) : Bits.weight n (snap n x) = tally (List.range n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [tally,List.range_succ_eq_map,List.filter_cons,List.filter_map]
    have e := ih (tail x)
    unfold tally tail at e
    cases h : x 0 <;> simp [snap,h,Bits.weight,e,tail]

def subtask (K : Keys) (b : Bool) := if b then Thresholds.lower K else K

def say : Nat → Keys → Nat → Run → Bool
  | 0,_,_,_ => false
  | n+1,K,0,x => active (n+1) K && x 0
  | n+1,K,t+1,x => active (n+1) K && say n (subtask K (x 0)) t (tail x)

def Agree (n : Nat) (K : Keys) (t : Nat) (x y : Run) :=
  ∀ j, j < t → say n K j x = say n K j y

variable {n t : Nat} {K : Keys} {x y : Run}

theorem split (on : active (n+1) K = true) :
    Agree (n+1) K (t+1) x y ↔
    x 0 = y 0 ∧ Agree n (subtask K (x 0)) t (tail x) (tail y) := by
  constructor
  · intro h
    have e : x 0 = y 0 := by simpa [say,on] using h 0 (by omega)
    exact ⟨e,fun j l => by simpa [say,on,← e] using h (j+1) (by omega)⟩
  · rintro ⟨e,h⟩ (_|j) l
    · simp [say,on,e]
    · simpa [say,on,← e] using h j (Nat.lt_of_succ_lt_succ l)

theorem individual (old : Agree n K t x y) (one : x t = y t) :
    say n K t x = say n K t y := by
  induction n generalizing K t x y with
  | zero => rfl
  | succ n ih =>
    cases t with
    | zero => simp [say,one]
    | succ t =>
      cases e : active (n+1) K
      · simp [say,e]
      · obtain ⟨a,h⟩ := (split e).mp old
        simp only [say,← a,ih h one]

def chair (n : Nat) (K : Keys) : Protocol Nat Bool :=
  fun t i x => if i = t then say n K t x else false

theorem record {n d t : Nat} (le : t ≤ d) :
    Same (individuals d) (chair n K) t x y ↔ Agree n K t x y := by
  constructor
  · intro h r lt
    simpa [chair] using h r lt r (List.mem_range.mpr (Nat.lt_of_lt_of_le lt le))
  · intro h r lt i _
    simp [chair,h _ lt]

theorem available (n : Nat) (K : Keys) : Local (individuals n) (chair n K) n := by
  intro t lt i _ x y sees h
  by_cases e : i = t
  · subst i
    have a := individual ((record (Nat.le_of_lt lt)).mp h) (sees t (by simp [individuals]))
    simp [chair,a]
  · simp [chair,e]

theorem transcript : Agree n K n x y ↔ SameFor n K (snap n x) (snap n y) := by
  induction n generalizing K x y with
  | zero =>
    exact ⟨fun _ => irrelevant (by simp [active]) _ _,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    cases e : active (n+1) K
    · refine ⟨fun _ => irrelevant (by simp [e]) _ _,?_⟩
      rintro _ (_|t) _ <;> simp [say,e]
    · rw [split e,snap,snap]
      by_cases h : x 0 = y 0
      · rw [← h]
        cases b : x 0
        · simp [subtask,negative,ih]
        · simp [subtask,positive,ih]
      · exact ⟨fun g => (h g.1).elim,fun a => (h (head e a)).elim⟩

end Delegation.Symmetric
