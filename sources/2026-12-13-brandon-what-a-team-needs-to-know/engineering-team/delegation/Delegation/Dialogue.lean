import Delegation.Balance

/-!
The number of prototypes can be chosen *after* seeing previous answers.
An exact bound still follows. Only realized paths face resource limits.
Continuations may read the entire reply vector, in its original order.
-/
namespace Delegation.Rounds

def decode (qs : List Nat) (v : Nat) :=
  qs.map fun t => decide (rank t qs ≤ v)

theorem decode_rank (qs : List Nat) (x : Nat) :
    decode qs (rank x qs) = raw x qs := by
  unfold decode raw
  apply List.map_congr_left
  intro t mem
  by_cases le : t ≤ x
  · simp [le,rank_mono le qs]
  · have strict : rank x qs < rank t qs := by
      have lt := rank_mono (show x ≤ t by omega) qs
      have diff : rank x qs ≠ rank t qs := by
        intro h
        have same := (raw_iff x t qs).mpr h
        unfold raw at same
        have d := List.map_inj_left.mp same t mem
        simp [le] at d
      omega
    simp [le,Nat.not_le_of_lt strict]

inductive Dialogue where
  | done (guess : Nat)
  | review (qs : List Nat) (next : List Bool → Dialogue)

def guess (x : Nat) : Dialogue → Nat
  | .done y => y
  | .review qs next => guess x (next (raw x qs))

def sizes (x : Nat) : Dialogue → List Nat
  | .done _ => []
  | .review qs next => qs.length :: sizes x (next (raw x qs))

def feasible (p : Dialogue) (r b n : Nat) : Prop :=
  ∀ x, x < n → guess x p = x ∧ (sizes x p).length ≤ r ∧ (sizes x p).sum ≤ b

def install : {bs : List Nat} → Session bs → Dialogue
  | _, .done y => .done y
  | _, .batch qs _ next => .review qs (fun bits => install (next (bits.count true)))

theorem count_eq_rank (x : Nat) (qs : List Nat) : (raw x qs).count true = rank x qs := by
  induction qs with
  | nil => rfl
  | cons t qs ih =>
    change ((decide (t ≤ x))::raw x qs).count true = _
    rw [List.count_cons,ih,rank]
    by_cases h : t ≤ x <;> simp [h,Nat.add_comm]

theorem install_spec {bs : List Nat} (p : Session bs) (x : Nat) :
    guess x (install p) = run x p ∧
    (sizes x (install p)).length = bs.length ∧ (sizes x (install p)).sum ≤ bs.sum := by
  induction p with
  | done y => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | batch qs limit next ih =>
    simp only [install,guess,sizes,run,count_eq_rank,List.length_cons,List.sum_cons]
    obtain ⟨eq,len,le⟩ := ih (rank x qs)
    exact ⟨eq,congrArg Nat.succ len,Nat.add_le_add limit le⟩

/-- Padded fixed schedule with the largest product among all allocations. -/
def batches (r b : Nat) := if r = 0 then [] else balanced r b

theorem length_batches (r b : Nat) : (batches r b).length = r := by
  by_cases h : r = 0
  · simp [batches,h]
  · simp [batches,h,balanced_length b (show 0 < r by omega)]

theorem budget_batches (r b : Nat) : (batches r b).sum ≤ b := by
  by_cases h : r = 0
  · simp [batches,h]
  · simp [batches,h,balanced_sum b (show 0 < r by omega)]

theorem max_batches {r b : Nat} {xs : List Nat} (len : xs.length = r) (cost : xs.sum ≤ b) :
    power xs ≤ power (batches r b) := by
  cases r with
  | zero =>
    have empty := List.length_eq_zero_iff.mp len
    simp [batches,empty]
  | succ r => exact balanced_optimal (Nat.zero_lt_succ _) len cost

/-- Overapproximate successful answers on paths that fit both caps. -/
def possible : Nat → Nat → Dialogue → List Nat
  | _, _, .done y => [y]
  | 0, _, .review _ _ => []
  | r+1, b, .review qs next =>
    if qs.length ≤ b then
      (List.range (qs.length+1)).flatMap
        (fun v => possible r (b-qs.length) (next (decode qs v)))
    else []

theorem possible_mem (x r b : Nat) (p : Dialogue)
    (rounds : (sizes x p).length ≤ r) (budget : (sizes x p).sum ≤ b) :
    guess x p ∈ possible r b p := by
  induction p generalizing r b with
  | done y => cases r <;> simp [guess,possible]
  | review qs next ih =>
    cases r with
    | zero => simp [sizes] at rounds
    | succ r =>
      simp only [sizes,List.length_cons,List.sum_cons] at rounds budget
      rw [possible,if_pos (by omega),guess]
      apply List.mem_flatMap.mpr
      refine ⟨rank x qs,List.mem_range.mpr (Nat.lt_succ_of_le (rank_le x qs)),?_⟩
      rw [decode_rank]
      exact ih _ _ _ (by omega) (by omega)

theorem possible_bound (r b : Nat) (p : Dialogue) :
    (possible r b p).length ≤ power (batches r b) := by
  induction p generalizing r b with
  | done y =>
    cases r <;> exact positive _
  | review qs next ih =>
    cases r with
    | zero => exact Nat.zero_le _
    | succ r =>
      rw [possible]
      split
      · rename_i fits
        apply Nat.le_trans (many_bound _ _ _ (fun v => ih (decode qs v) r (b-qs.length)))
        rw [List.length_range]
        apply max_batches (xs := qs.length :: batches r (b-qs.length))
        · rw [List.length_cons,length_batches]
        · rw [List.sum_cons]
          have := budget_batches r (b-qs.length)
          omega
      · exact Nat.zero_le _

/-- Allowing arbitrary adaptive batch sizes does not buy more worst-case
capacity. Adaptive placement of cuts still matters. -/
theorem frontier (r b n : Nat) :
    (∃ p, feasible p r b n) ↔ n ≤ power (batches r b) := by
  constructor
  · rintro ⟨p,ok⟩
    apply Nat.le_trans _ (possible_bound r b p)
    apply Color.size_of_prefix
    intro x hx
    obtain ⟨eq,hr,hb⟩ := ok x hx
    exact eq ▸ possible_mem x r b p hr hb
  · intro le
    let s := schedule (batches r b) 0
    refine ⟨install s,?_⟩
    intro x hx
    obtain ⟨eq,len,cost⟩ := install_spec s x
    refine ⟨eq.trans (schedule_correct _ _ _ (Nat.zero_le _) (by omega)),?_,?_⟩
    · rw [len,length_batches]; exact Nat.le_refl _
    · exact Nat.le_trans cost (budget_batches _ _)

def Tight (r b n : Nat) : Prop :=
  (∃ p, feasible p r b n) ∧ ¬ ∃ p, feasible p r (b-1) n

theorem threshold_1024 :
    Tight 1 1023 1024 ∧ Tight 2 62 1024 ∧ Tight 5 15 1024 ∧ Tight 10 10 1024 := by
  simp only [Tight,frontier]
  decide

end Delegation.Rounds
