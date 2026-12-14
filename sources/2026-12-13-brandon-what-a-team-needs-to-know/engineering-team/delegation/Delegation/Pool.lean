import Delegation.Reserve
import Delegation.Exchange

/-!
Average feasibility and liquidity. Rotate specialist roles, one job at
a time. A common initial reserve is needed even when a whole cycle leaves
every account in surplus. Perfect foresight and arbitrary reordering
cannot remove the first job's shortfall.
-/
namespace Delegation.Pool
open Load Reserve Linear

variable {k : Nat}

def pays (s : Nat) (i j : Fin k) := focus s j i

def Buffered (cycle : List (Fin k)) (c s b : Nat) :=
  ∀ i : Fin k, ∀ n, Safe (fun _ => c) (pays s i) (cycles cycle (n+1)) b

theorem first_job {xs : List (Fin k)} {b c s : Nat} (nonempty : xs ≠ [])
    (safe : ∀ i, Safe (fun _ => c) (pays s i) xs b) :
    s-c ≤ b := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have le := safe x [x] ⟨xs,rfl⟩
    simp [pays,focus,total] at le
    omega

theorem rotation {xs : List (Fin k)} (visit : xs.Perm (List.finRange k))
    (live : 0 < k) (c s b : Nat) :
    Buffered xs c s b ↔ s ≤ k*c ∧ s-c ≤ b := by
  have len := visit.length_eq
  rw [List.length_finRange] at len
  have sum (i : Fin k) : total xs (pays s i) = s :=
    (Sums.perm visit _).trans (mixture k s i)
  constructor
  · intro safe
    let x : Fin k := ⟨0,live⟩
    have h := ((sustainable _ _ xs b).mp (safe x)).1
    rw [sum x,Sums.constant,len] at h
    have init : ∀ i, Safe (fun _ => c) (pays s i) xs b := by
      intro i
      simpa [cycles] using safe i 0
    exact ⟨h,first_job (fun eq => by simp [eq] at len; omega) init⟩
  · rintro ⟨surplus,initial⟩ i
    apply (sustainable _ _ _ _).mpr
    constructor
    · rw [sum i,Sums.constant,len]; exact surplus
    · rw [← Reserve.exact]
      intro ys sub
      by_cases nil : ys = []
      · rw [nil]; exact Nat.zero_le _
      have high := sublist (pays s i) sub.sublist
      rw [sum] at high
      have nonempty : 1 ≤ ys.length := by cases ys <;> simp_all
      have low := Nat.mul_le_mul_right c nonempty
      rw [Nat.one_mul] at low
      rw [Sums.constant]; omega

/-- Each cycle is strictly under quota. Every prefix, for arbitrarily
many cycles, is safe exactly when the opening reserve covers one job. -/
theorem tight (many : 2 ≤ k) {c : Nat} (positive : 2 ≤ c) (b : Nat) :
    Buffered (List.finRange k) c (k*c-1) b ↔ k*c-1-c ≤ b := by
  have := Nat.mul_le_mul_right c many
  rw [rotation (List.Perm.refl _) (by omega)]
  omega

def spending (c s : Nat) (i : Fin k) (job : Exchange.Channel k) :=
  Exchange.usage c s job i

/-- Repeating a generalist job earns no slack. With no reserve, there
is no first occasion on which a specialist can take over. -/
theorem never_starts {c s : Nat} (large : c < s) (xs : List (Exchange.Channel k)) :
    (∀ i, Safe (fun _ => c) (spending c s i) xs 0) ↔
      ∀ job, job ∈ xs → job = none := by
  induction xs with
  | nil => simp [Reserve.exact,required]
  | cons x xs ih =>
    cases x with
    | none =>
      have eq (i : Fin k) :
          Safe (fun _ => c) (spending c s i) (none::xs) 0 ↔
          Safe (fun _ => c) (spending c s i) xs 0 := by
        rw [Reserve.exact,required,Reserve.exact]
        change c + _ - c ≤ 0 ↔ _
        omega
      simp [eq,ih]
    | some j =>
      have bad : ¬∀ i, Safe (fun _ => c) (spending c s i) (some j::xs) 0 := by
        intro safe
        have pay := safe j [some j] ⟨xs,rfl⟩
        simp [spending,total,Exchange.usage,focus] at pay
        omega
      simp [bad]

end Delegation.Pool
