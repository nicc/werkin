import Delegation.Segments

/-!
A staff of r+1 people. Each flag is hidden from only its assigned
owner and visible to everyone else. The order of the omissions can
change latency arbitrarily, including with very high overlap.
-/
namespace Delegation.First

def omissions (r : Nat) (color : Nat → Nat) : Staff Nat :=
  ⟨List.range (r+1),fun i j => decide (color j ≠ i)⟩

def striped (r : Nat) := omissions r (· % (r+1))
def grouped (r m : Nat) := omissions r (· / m)

theorem together (r : Nat) (color : Nat → Nat) (xs : List Nat) (len : xs.length ≤ r) :
    ∃ i, i ∈ (omissions r color).people ∧ ∀ j, j ∈ xs → (omissions r color).view i j = true := by
  apply Classical.byContradiction
  intro none
  have h : r+1 ≤ (xs.map color).length := by
    apply Color.size_of_prefix
    intro i lt
    apply Classical.byContradiction
    intro a
    apply none
    refine ⟨i,List.mem_range.mpr lt,?_⟩
    intro j mem
    exact decide_eq_true fun e => a (List.mem_map.mpr ⟨j,mem,e⟩)
  simp at h
  omega

theorem window {p i : Nat} (lo : i < p) (k : Nat) :
    ∃ j, k ≤ j ∧ j < k+p ∧ j % p = i := by
  have a := Nat.mod_add_div k p
  have b := Nat.mod_lt k (by omega : 0 < p)
  by_cases h : k % p ≤ i
  · exact ⟨i+p*(k/p),by omega,by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]⟩
  · refine ⟨i+p*(k/p+1),?_,?_,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]⟩ <;>
      rw [Nat.mul_succ] <;> omega

theorem gaps (r : Nat) : Width (striped r) r := by
  intro i m k e h
  obtain ⟨j,a,b,c⟩ := window (List.mem_range.mp m) k
  by_cases l : k+r < e
  · have u := h j a (by omega)
    simp [striped,omissions,c] at u
  · omega

theorem speed_achieved (n r t : Nat) :
    through (striped r) n t = min n (t*r) := by
  induction t with
  | zero => simp [through]
  | succ t ih =>
    refine Nat.le_antisymm (Nat.le_min.mpr ⟨within _ _ _,throughput (gaps _) _ _⟩) ?_
    obtain ⟨i,m,see⟩ := together r (· % (r+1)) ((List.range r).map (t*r+·)) (by simp)
    refine step_bound m ?_ (Nat.min_le_left _ _)
    intro j l h
    rw [ih] at l
    rw [Nat.succ_mul] at h
    exact see _ (List.mem_map.mpr ⟨j-t*r,List.mem_range.mpr (by omega),by omega⟩)

theorem striped_deadline (n r t : Nat) : Feasible (striped r) n t ↔ n ≤ t*r := by
  unfold Feasible
  rw [decide_rounds,speed_achieved]
  omega

theorem one (s : Staff Nat) (n : Nat) (pos : 0 < n) :
    Feasible s n 1 ↔ ∃ i, i ∈ s.people ∧ Has (s.view i) 0 n := by
  unfold Feasible
  rw [decide_rounds]
  change reach s n 0 = n ↔ _
  constructor
  · intro done
    obtain ⟨i,mem,c⟩ := best s n 0 (by omega)
    exact ⟨i,mem,by rw [← done,← c]; exact span_covers _ _ _⟩
  · rintro ⟨i,m,h⟩
    exact Nat.le_antisymm (ceiling _ _ (Nat.zero_le _)) (step_bound m h (Nat.le_refl _))

theorem block_deadline {r m : Nat} (hr : 0 < r) (hm : 0 < m) :
    Feasible (grouped r m) ((r+1)*m) 2 ∧ ¬ Feasible (grouped r m) ((r+1)*m) 1 := by
  have bounds : m ≤ (r+1)*m := by rw [Nat.succ_mul]; omega
  constructor
  · apply (decide_rounds _ _ _).mpr
    have a : m ≤ through (grouped r m) ((r+1)*m) 1 := by
      refine step_bound (i := 1) (List.mem_range.mpr (by omega)) ?_ bounds
      intro j _ lt
      simp [grouped,omissions,Nat.div_eq_of_lt lt]
    refine Nat.le_antisymm (within _ _ _) (step_bound (i := 0)
      (List.mem_range.mpr (by omega)) ?_ (Nat.le_refl _))
    intro j l _
    have h : 1 ≤ j / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.one_mul]; exact Nat.le_trans a l)
    exact decide_eq_true (Nat.ne_of_gt h)
  · intro h
    obtain ⟨i,mem,c⟩ := (one _ _ (by omega)).mp h
    have a := List.mem_range.mp mem
    have e : i*m < (r+1)*m := Nat.mul_lt_mul_of_pos_right a hm
    have b := c _ (Nat.zero_le _) e
    simp [grouped,omissions,Nat.mul_div_cancel _ hm] at b

theorem contrast :
    (Feasible (striped 9) 1000 112 ∧ ¬ Feasible (striped 9) 1000 111) ∧
    (Feasible (grouped 9 100) 1000 2 ∧ ¬ Feasible (grouped 9 100) 1000 1) :=
  ⟨⟨(striped_deadline _ _ _).mpr (by decide),fun h => (by decide : ¬1000 ≤ 111*9)
    ((striped_deadline _ _ _).mp h)⟩,block_deadline (r := 9) (m := 100) (by decide) (by decide)⟩

end Delegation.First
