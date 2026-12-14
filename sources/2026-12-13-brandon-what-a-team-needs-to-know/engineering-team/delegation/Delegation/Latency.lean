import Delegation.Release

/-!
Serial latency budgets. Summed durations can absorb a local overrun
when another stage finishes early. The upper bound remains tight.
-/
namespace Delegation.Window.Latency

structure Stage where
  budget : Nat
  duration : Nat → Nat

def late (s : Stage) : Row := fun i => decide (s.budget < s.duration i)

def overrun (ss : List Stage) : Row :=
  fun i => decide ((ss.map Stage.budget).sum < (ss.map (fun s => s.duration i)).sum)

def observed (n : Nat) (ss : List Stage) := margins n (ss.map late)
def global (n : Nat) (ss : List Stage) := count n (overrun ss)

theorem below (ss : List Stage) (i : Nat) (ok : depth (ss.map late) i = 0) :
    (ss.map (fun s => s.duration i)).sum ≤ (ss.map Stage.budget).sum := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    rw [List.map_cons,depth] at ok
    have h := ih (by omega)
    have first : s.duration i ≤ s.budget := by
      simp only [bit,late,decide_eq_true_eq] at ok
      split at ok <;> omega
    exact Nat.add_le_add first h

theorem serial_bound (n : Nat) (ss : List Stage) :
    global n ss ≤ misses n 1 (ss.map late) := by
  apply total_mono
  intro i _
  change bit (overrun ss i) ≤ bit (quorum 1 (ss.map late) i)
  by_cases h : depth (ss.map late) i = 0
  · have ontime := below ss i h
    simp [overrun,bit,Nat.not_lt.mpr ontime]
  · have big : 1 ≤ depth (ss.map late) i := by omega
    simp [quorum,big,bit]
    split <;> decide

theorem sum_bound (m : Nat) (bs : List Nat) : credits m bs ≤ bs.sum := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih => exact Nat.add_le_add (Nat.min_le_right m b) ih

theorem sum_credits (m : Nat) (bs : List Nat) : min m bs.sum ≤ credits m bs := by
  induction bs with
  | nil => simp [credits]
  | cons b bs ih =>
    rw [List.sum_cons,credits]
    omega

theorem one_upper (n : Nat) (bs : List Nat) : upper n 1 bs = min n bs.sum := by
  apply Nat.le_antisymm
  · have ⟨le,h⟩ := upper_spec n 1 bs
    rw [Nat.one_mul] at h
    exact Nat.le_min.mpr ⟨le,Nat.le_trans h (sum_bound _ _)⟩
  · apply (upper_iff _ _ _ _).mpr
    refine ⟨Nat.min_le_left _ _,?_⟩
    have low := sum_credits (min n bs.sum) bs
    rw [Nat.one_mul]
    omega

theorem universal (n : Nat) (ss : List Stage) :
    global n ss ≤ min n (observed n ss).sum := by
  rw [← one_upper]
  apply Nat.le_trans (serial_bound n ss)
  exact ((interval (valid_margins n (ss.map late)) 1 _).mp ⟨ss.map late,rfl,rfl⟩).2

/-- Realize any Boolean matrix with late durations one unit over
budget and all other durations exactly at budget. -/
def lift : List Nat → List Row → List Stage
  | d::ds, x::xs => ⟨d,fun i => d + bit (x i)⟩ :: lift ds xs
  | _, _ => []

theorem lift_spec (ds : List Nat) (xs : List Row) (len : ds.length = xs.length) :
    (lift ds xs).map Stage.budget = ds ∧ (lift ds xs).map late = xs ∧
    ∀ i, ((lift ds xs).map fun s => s.duration i).sum = ds.sum + depth xs i := by
  induction ds generalizing xs with
  | nil =>
    have : xs = [] := List.length_eq_zero_iff.mp len.symm
    simp [this,lift,depth]
  | cons d ds ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨bd,hit,level⟩ := ih xs (Nat.succ.inj len)
      have flag : late ⟨d,fun i => d + bit (x i)⟩ = x := by
        funext i
        cases h : x i <;> simp [late,h,bit]
      refine ⟨by simp [lift,bd],by simp [lift,hit,flag],?_⟩
      intro i
      simp only [lift,List.map_cons,List.sum_cons,depth,level]
      omega

theorem lift_flag (ds : List Nat) (xs : List Row) (len : ds.length = xs.length) :
    overrun (lift ds xs) = quorum 1 xs := by
  funext i
  obtain ⟨budget,_,level⟩ := lift_spec ds xs len
  simp only [overrun,budget,level,quorum]
  have iff : ds.sum < ds.sum + depth xs i ↔ 1 ≤ depth xs i := by omega
  simp only [iff]

/-- The worst aggregate count is attainable for *every* set of
nonnegative stage budgets, including heterogeneous budgets. -/
theorem serial_sharp {n : Nat} {bs : List Nat} (valid : Valid n bs)
    (ds : List Nat) (len : ds.length = bs.length) :
    ∃ ss, ss.map Stage.budget = ds ∧ observed n ss = bs ∧ global n ss = min n bs.sum := by
  obtain ⟨xs,same,big⟩ := (endpoints valid 1).2
  have size : ds.length = xs.length := by simpa [margins,← same] using len
  obtain ⟨bd,hit,_⟩ := lift_spec ds xs size
  refine ⟨lift ds xs,bd,?_,?_⟩
  · rw [observed,hit,same]
  · rw [global,lift_flag ds xs size,← one_upper]
    exact big

theorem sharp_pass {n : Nat} {bs : List Nat} (valid : Valid n bs)
    (ds : List Nat) (len : ds.length = bs.length) (z : Nat) :
    (∀ ss, ss.map Stage.budget = ds → observed n ss = bs → global n ss ≤ z) ↔
    min n bs.sum ≤ z := by
  constructor
  · intro h
    obtain ⟨ss,bd,hit,eq⟩ := serial_sharp valid ds len
    rw [← eq]
    exact h ss bd hit
  · intro le ss _ same
    have bound := universal n ss
    rw [same] at bound
    exact Nat.le_trans bound le

end Delegation.Window.Latency
