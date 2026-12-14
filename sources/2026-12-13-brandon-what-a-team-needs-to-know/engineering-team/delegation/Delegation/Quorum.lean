import Delegation.Rotation

/-!
The entire set of possible system-wide missed-request counts from
per-service counts, with a witness matrix for each feasible count.
No stochastic independence, symmetry or stationarity.
-/
namespace Delegation.Window

def Valid (n : Nat) (bs : List Nat) : Prop := ∀ b, b ∈ bs → b ≤ n
def Possible (n k : Nat) (bs : List Nat) (m : Nat) : Prop :=
  ∃ xs, margins n xs = bs ∧ misses n k xs = m

def Checks (n k : Nat) (bs : List Nat) (m : Nat) : Prop :=
  m ≤ n ∧ k*m ≤ credits m bs ∧
    (bs.length+1-k)*(n-m) ≤ credits (n-m) (tokens n bs)

instance (n k : Nat) (bs : List Nat) (m : Nat) : Decidable (Checks n k bs m) := by
  unfold Checks
  infer_instance

theorem valid_margins (n : Nat) (xs : List Row) : Valid n (margins n xs) := by
  intro b h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact count_le _ _

theorem negative_margins (n : Nat) (xs : List Row) :
    margins n (xs.map (fun x j => !x j)) = tokens n (margins n xs) := by
  simp [margins,tokens,List.map_map,Function.comp_def,count_flip]

theorem negative_misses (n k : Nat) (xs : List Row) :
    misses n (xs.length+1-k) (xs.map (fun x j => !x j)) = n - misses n k xs := by
  rw [misses,quorum_flip,count_flip]
  rfl

theorem necessary (n k : Nat) (xs : List Row) :
    Checks n k (margins n xs) (misses n k xs) := by
  refine ⟨count_le _ _,demand n k xs,?_⟩
  have dual := demand n (xs.length+1-k) (xs.map (fun x j => !x j))
  rw [negative_margins,negative_misses] at dual
  simpa only [margins,List.length_map] using dual

theorem share_enough {m k i z : Nat} (lt : i < m) (le : k*m ≤ z) :
    k ≤ share m z i := by
  exact Nat.le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr le) (Nat.le_add_right _ _)

theorem sharp_mask {n k m : Nat} {bs : List Nat} (valid : Valid n bs)
    (ok : Checks n k bs m) (j : Nat) (lt : j < n) :
    quorum k (build n m bs 0 0) j = decide (j < m) := by
  obtain ⟨cut,left,right⟩ := ok
  let xs := build n m bs 0 0
  have len : xs.length = bs.length := by
    have eq := congrArg List.length (build_margins cut valid 0 0)
    simpa only [margins,List.length_map] using eq
  have zero (w i : Nat) : share w 0 i = 0 := by simp [share,bit]
  by_cases hj : j < m
  · have level := build_left (n := n) hj bs 0 0
    rw [zero,Nat.add_zero,Nat.zero_add] at level
    have enough := share_enough hj left
    rw [← level] at enough
    simp [quorum,enough,hj]
  · let i := j-m
    have index : m+i = j := by unfold i; omega
    have tail : i < n-m := by unfold i; omega
    have level := build_right tail bs 0 0
    rw [zero,Nat.add_zero,Nat.zero_add,index] at level
    have enough := share_enough tail right
    rw [← level] at enough
    have complement := depth_complement xs j
    change bs.length + 1 - k ≤ depth (xs.map (fun x j => !x j)) j at enough
    have small : ¬ k ≤ depth xs j := by omega
    change decide (k ≤ depth xs j) = _
    simp [small,hj]

theorem construct {n k m : Nat} {bs : List Nat} (valid : Valid n bs)
    (ok : Checks n k bs m) :
    margins n (build n m bs 0 0) = bs ∧ misses n k (build n m bs 0 0) = m := by
  refine ⟨build_margins ok.1 valid 0 0,?_⟩
  rw [misses,count_congr (sharp_mask valid ok),count_prefix,Nat.min_eq_right ok.1]

/-- Exact finite characterization, including infeasible row summaries,
empty windows, threshold zero and thresholds above service count. -/
theorem exact (n k : Nat) (bs : List Nat) (m : Nat) :
    Possible n k bs m ↔ Valid n bs ∧ Checks n k bs m := by
  constructor
  · rintro ⟨xs,rfl,rfl⟩
    exact ⟨valid_margins _ _,necessary _ _ _⟩
  · rintro ⟨valid,ok⟩
    exact ⟨_,construct valid ok⟩

/-- A concrete report always corresponds to some matrix when each
reported count fits. In this witness all flags occur as early as possible. -/
theorem realize {n : Nat} {bs : List Nat} (valid : Valid n bs) :
    ∃ xs, margins n xs = bs := by
  refine ⟨bs.map (fun b i => decide (i < b)),?_⟩
  unfold margins
  rw [List.map_map]
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id bs)
  intro b h
  exact (count_prefix n b).trans (Nat.min_eq_right (valid b h))

end Delegation.Window
