import Delegation.PublicDelay

/-!
The minimum rolling summary determines a prefix of the newest bits.
Expose that whole prefix concurrently. Read the remaining flags in
order, falling silent as soon as the decision is forced.
-/
namespace Delegation.Symmetric
open First Thresholds Gap

def sprint (n k : Nat) (K : Keys) : Protocol Nat Bool
  | 0,i,x => if i < k then x i else false
  | t+1,i,x => if i = k+t then say n K i x else false

variable {n k t g d : Nat} {K : Keys} {x y : Run}

theorem from_prefix (data : ∀ i, i < k → x i = y i) :
    Agree n K k x y := by
  induction k with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    have old := ih (fun i h => data _ (by omega))
    intro i lt
    by_cases l : i < k
    · exact old i l
    · rw [show i = k by omega]
      exact individual old (data k (by omega))

theorem replay (le : k ≤ n) (eq : Same (individuals n) (sprint n k K) (t+1) x y) :
    Agree n K (min n (k+t)) x y := by
  have base : Agree n K k x y := by
    apply from_prefix
    intro i lo
    have m : i ∈ (individuals n).people := List.mem_range.mpr (by omega)
    simpa [sprint,lo] using eq 0 (by omega) i m
  intro j lt
  by_cases early : j < k
  · exact base j early
  · have m : j ∈ (individuals n).people := List.mem_range.mpr (by omega)
    have a := eq (j-k+1) (by omega) j m
    simpa [sprint,show k+(j-k) = j by omega] using a

theorem speed (K : Keys) (le : k ≤ n) (d : Nat) :
    Local (individuals n) (sprint n k K) d := by
  intro r _ i m x y v old
  have own := v i (by simp [individuals])
  cases r with
  | zero => simp [sprint,own]
  | succ t =>
    by_cases eq : i = k+t
    · have h := replay le old
      have bound := List.mem_range.mp m
      rw [← eq,Nat.min_eq_right (Nat.le_of_lt bound)] at h
      simp only [sprint,if_pos eq]
      exact individual h own
    · simp [sprint,eq]

theorem at_index (n : Nat) (x : Run) {i : Nat} (l : i < n) :
    Bits.peek n (snap n x) i = x i := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (tail x) (by omega)

theorem whole (long : Largest n K g) (deadline : g+1 ≤ d) :
    Same (individuals n) (sprint n (n-g) K) d x y ↔ SameFor n K (snap n x) (snap n y) := by
  constructor
  · intro eq
    have r := replay (Nat.sub_le n g) (restrict eq deadline)
    rw [Nat.min_eq_left (by omega)] at r
    exact transcript.mp r
  · intro ok t _ i m
    have l := List.mem_range.mp m
    cases t with
    | zero =>
      by_cases h : i < n-g
      · have same := determined long.2 ok i (by omega)
        rw [at_index _ _ l,at_index _ _ l] at same
        simp [sprint,h,same]
      · simp [sprint,h]
    | succ t =>
      have same := transcript.mpr ok i l
      simp [sprint,same]

theorem fast {A : Type} {f : Nat → A} (e : Changes f K) (long : Largest n K g)
    (deadline : g+1 ≤ d) :
    Local (individuals n) (sprint n (n-g) K) d ∧ Computes (sprint n (n-g) K) n d f ∧
    Limit (individuals n) (sprint n (n-g) K) d (capacity n K) := by
  have same (u v : Run) :
      Same (individuals n) (sprint n (n-g) K) d u v ↔ Same (individuals n) (chair n K) n u v :=
    (whole long deadline).trans (transcript.symm.trans (record (Nat.le_refl _)).symm)
  refine ⟨speed _ (Nat.sub_le n g) _,fun x y h => capable e _ _ _ ((same x y).mp h),?_⟩
  intro rs diff
  apply bounded (n := n) (K := K) (Nat.le_refl _)
  exact diff.imp fun {a b} ne h => ne ((same a b).mpr h)

end Delegation.Symmetric
