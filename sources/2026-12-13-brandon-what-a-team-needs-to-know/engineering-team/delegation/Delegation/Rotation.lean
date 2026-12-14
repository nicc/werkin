import Delegation.Window

/-!
Place requests cyclically. The i-th column of m receives k/m full
turns plus a single hit if it lies in the remainder. A run of at most m
successive tokens therefore contributes zero or one hit to each column.
-/
namespace Delegation.Window

def share (m k i : Nat) := k/m + bit (decide (i < k%m))

theorem shares (k : Nat) {m : Nat} (pos : 0 < m) :
    total m (share m k) = k := by
  unfold share
  rw [total_add,total_const]
  change m*(k/m) + count m (fun i => decide (i < k%m)) = k
  rw [count_prefix,Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt k pos))]
  exact Nat.div_add_mod k m

theorem share_mono {m k l : Nat} (pos : 0 < m) (le : k ≤ l) (i : Nat) :
    share m k i ≤ share m l i := by
  have old := Nat.div_add_mod k m
  have new := Nat.div_add_mod l m
  have div : k / m ≤ l / m := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    omega
  unfold share bit
  have notBack : k/m = l/m → k%m ≤ l%m := by
    intro eq
    rw [eq] at old
    omega
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

theorem one_turn {m : Nat} (pos : 0 < m) (s i : Nat) :
    share m (s+m) i = share m s i + 1 := by
  unfold share
  rw [Nat.add_div_right s pos,Nat.add_mod_right]
  omega

def pulse (m s b : Nat) : Row :=
  fun i => decide (share m s i < share m (s + min m b) i)

theorem pulse_add (m s b i : Nat) (lt : i < m) :
    bit (pulse m s b i) + share m s i = share m (s+min m b) i := by
  have pos : 0 < m := by omega
  have ge := share_mono pos (show s ≤ s + min m b by omega) i
  have le := share_mono pos (show s + min m b ≤ s+m by omega) i
  rw [one_turn pos] at le
  simp only [pulse,bit,decide_eq_true_eq]
  split <;> omega

theorem pulse_size (m s b : Nat) : count m (pulse m s b) = min m b := by
  cases m with
  | zero => simp [count,total]
  | succ m =>
    have pos := Nat.zero_lt_succ m
    have agg : total (m+1) (fun i => bit (pulse (m+1) s b i) + share (m+1) s i) =
        total (m+1) (share (m+1) (s+min (m+1) b)) :=
      total_congr (pulse_add _ _ _)
    rw [total_add,shares s pos,shares _ pos] at agg
    unfold count
    omega

/-- Restrict the first signal to the first part of the window.
The second signal reports complementary hits on the remainder. -/
def combine (m : Nat) (left right : Row) : Row :=
  fun i => if i < m then left i else !(right (i-m))

theorem combine_size {n m b : Nat} (cut : m ≤ n) (valid : b ≤ n) (s t : Nat) :
    count n (combine m (pulse m s b) (pulse (n-m) t (n-b))) = b := by
  let x := combine m (pulse m s b) (pulse (n-m) t (n-b))
  have first : count m x = min m b := by
    rw [← pulse_size m s b]
    apply count_congr
    intro i lt
    simp [x,combine,lt]
  have last : count (n-m) (fun i => x (m+i)) = (n-m) - min (n-m) (n-b) := by
    rw [← pulse_size (n-m) t (n-b),← count_flip]
    apply count_congr
    intro i _
    simp only [x,combine,if_neg (by omega : ¬m+i < m),Nat.add_sub_cancel_left]
  have appendEq := count_append m (n-m) x
  rw [Nat.add_sub_of_le cut,first,last] at appendEq
  change count n x = b
  omega

def tokens (n : Nat) (bs : List Nat) := bs.map (fun b => n-b)

def build (n m : Nat) : List Nat → Nat → Nat → List Row
  | [], _, _ => []
  | b::bs, s, t =>
    combine m (pulse m s b) (pulse (n-m) t (n-b)) ::
      build n m bs (s+min m b) (t+min (n-m) (n-b))

theorem build_margins {n m : Nat} {bs : List Nat} (cut : m ≤ n)
    (valid : ∀ b, b ∈ bs → b ≤ n) (s t : Nat) :
    margins n (build n m bs s t) = bs := by
  induction bs generalizing s t with
  | nil => rfl
  | cons b bs ih =>
    rw [build]
    unfold margins
    rw [List.map_cons,combine_size cut (valid b List.mem_cons_self)]
    exact congrArg (List.cons b) (ih (fun x h => valid x (List.mem_cons_of_mem _ h)) _ _)

theorem build_left {n m i : Nat} (lt : i < m) (bs : List Nat) (s t : Nat) :
    depth (build n m bs s t) i + share m s i =
      share m (s + credits m bs) i := by
  induction bs generalizing s t with
  | nil => simp [build,depth,credits]
  | cons b bs ih =>
    simp only [build,depth,combine,if_pos lt,credits]
    have old := pulse_add m s b i lt
    have new := ih (s+min m b) (t + min (n-m) (n-b))
    rw [← Nat.add_assoc s]
    omega

theorem build_right {n m i : Nat} (lt : i < n-m) (bs : List Nat) (s t : Nat) :
    depth ((build n m bs s t).map (fun x j => !x j)) (m+i) + share (n-m) t i =
      share (n-m) (t + credits (n-m) (tokens n bs)) i := by
  induction bs generalizing s t with
  | nil => simp [build,depth,credits,tokens]
  | cons b bs ih =>
    have split : tokens n (b::bs) = (n-b)::tokens n bs := rfl
    simp only [build,List.map_cons,depth,combine,if_neg (by omega : ¬m+i < m),
      Nat.add_sub_cancel_left,Bool.not_not,split,credits]
    have old := pulse_add (n-m) t (n-b) i lt
    have new := ih (s + min m b) (t + min (n-m) (n-b))
    rw [← Nat.add_assoc t]
    omega

end Delegation.Window
