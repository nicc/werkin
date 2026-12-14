import Delegation.Latency
import Delegation.Serial

/-!
Three stages change the inference. Serial durations are either zero
or one. Each service consumes one unit on exactly one request in the
whole window. Its exact duration histogram is therefore known.
-/
namespace Delegation.Window.Binary

def durations (xs : List Row) (i : Nat) := xs.map (fun x => bit (x i))

theorem sum_depth (xs : List Row) (i : Nat) :
    (durations xs i).sum = depth xs i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change bit (x i) + (durations xs i).sum = bit (x i) + depth xs i
    rw [ih]

def exceeds (n d : Nat) (xs : List Row) :=
  count n (fun i => decide (d < (durations xs i).sum))

theorem as_quorum (n d : Nat) (xs : List Row) : exceeds n d xs = misses n (d+1) xs := by
  apply count_congr
  intro i _
  simp only [sum_depth,quorum]
  rfl

/-- The two local quantities supplied to the union bound. -/
def late (x : Row) (a : Nat) : Row := fun i => decide (a < bit (x i))

def localSum (n : Nat) : List Row → List Nat → Nat
  | x::xs, a::ds => count n (late x a) + localSum n xs ds
  | _, _ => 0

theorem local_ones (n : Nat) {xs : List Row} {ds : List Nat}
    (same : margins n xs = List.replicate ds.length 1) :
    localSum n xs ds = ds.countP (fun a => decide (a = 0)) := by
  induction ds generalizing xs with
  | nil => cases xs <;> rfl
  | cons a ds ih =>
    cases xs with
    | nil => simp [margins,List.replicate_succ] at same
    | cons x xs =>
      simp only [margins,List.map_cons,List.length_cons,List.replicate_succ,List.cons.injEq] at same
      rw [localSum,ih same.2,List.countP_cons]
      by_cases h : a = 0
      · have eq : late x a = x := by
          funext i
          cases e : x i <;> simp [late,h,e,bit]
        rw [eq,same.1]
        simp [h,Nat.add_comm]
      · have eq : late x a = fun _ => false := by
          funext i
          cases e : x i <;> simp [late,e,bit] <;> omega
        rw [eq]
        simp [h,count,bit,total_const]

theorem zeros (ds : List Nat) :
    ds.length ≤ ds.sum + ds.countP (fun a => decide (a = 0)) := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons a ds ih =>
    rw [List.length_cons,List.sum_cons,List.countP_cons]
    simp only [decide_eq_true_eq]; split <;> omega

def cuts (d : Nat) := List.replicate d 1 ++ List.replicate (d+1) 0

theorem cuts_cost (d : Nat) :
    (cuts d).length = 2*d+1 ∧ (cuts d).sum = d ∧
    (cuts d).countP (fun a => decide (a = 0)) = d+1 := by
  have append (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  have no : (List.replicate d 1).countP (fun a => decide (a = 0)) = 0 := by
    rw [List.countP_eq_zero]
    intro a mem
    have eq := (List.mem_replicate.mp mem).2
    simp [eq]
  have all : (List.replicate (d+1) 0).countP (fun a => decide (a = 0)) = d+1 := by
    apply Eq.trans (List.countP_eq_length.mpr ?_) (List.length_replicate)
    intro a mem
    simp [(List.mem_replicate.mp mem).2]
  unfold cuts
  rw [List.length_append,append,List.countP_append,no,all]
  simp [List.sum_replicate_nat]; omega

theorem one_per_row (m n : Nat) (pos : 0 < m) : credits m (List.replicate n 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,credits,ih,Nat.min_eq_right pos,Nat.add_comm]

theorem exact_worst {n : Nat} (pos : 0 < n) (d : Nat) :
    upper n (d+1) (List.replicate (2*d+1) 1) = 1 := by
  apply upper_at pos
  · rw [one_per_row _ _ (by decide)]
    omega
  · right
    rw [one_per_row _ _ (by decide)]
    omega

/-- An unbounded gap. The exact worst-case number of end-to-end
violations is one, but the best split of the same deadline followed
by a union bound reports d+1, even with complete local histograms. -/
theorem split_gap {n d : Nat} (space : d+1 ≤ n) :
    let bs := List.replicate (2*d+1) 1
    (∃ xs, margins n xs = bs ∧ exceeds n d xs = 1) ∧
    (∀ xs, margins n xs = bs → exceeds n d xs ≤ 1) ∧
    (∀ xs, margins n xs = bs →
      (∀ ds, ds.length = 2*d+1 → ds.sum ≤ d → d+1 ≤ min n (localSum n xs ds)) ∧
      ((cuts d).length = 2*d+1 ∧ (cuts d).sum = d ∧ min n (localSum n xs (cuts d)) = d+1)) := by
  intro bs
  have valid : Valid n bs := by
    intro b mem
    have : b = 1 := (List.mem_replicate.mp mem).2
    omega
  have eq : upper n (d+1) bs = 1 := exact_worst (by omega) d
  refine ⟨?_,?_,?_⟩
  · obtain ⟨xs,same,worst⟩ := (endpoints valid (d+1)).2
    exact ⟨xs,same,(as_quorum n d xs).trans (worst.trans eq)⟩
  · intro xs same
    rw [as_quorum]
    apply Nat.le_trans _ (Nat.le_of_eq eq)
    exact ((interval valid _ _).mp ⟨xs,same,rfl⟩).2
  · intro xs same
    have localEq (ds : List Nat) (len : ds.length = 2*d+1) :
        localSum n xs ds = ds.countP (fun a => decide (a = 0)) :=
      local_ones n (by rw [len]; exact same)
    have proof := cuts_cost d
    refine ⟨?_,proof.1,proof.2.1,?_⟩
    · intro ds len cost
      rw [localEq ds len]
      have := zeros ds
      omega
    · rw [localEq _ proof.1,proof.2.2,Nat.min_eq_right space]

end Delegation.Window.Binary
