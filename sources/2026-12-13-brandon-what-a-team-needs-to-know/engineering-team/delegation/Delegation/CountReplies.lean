import Delegation.CountLower

/-! A batch has exactly one transcript per assignment of its free bits.
Remaining coordinates can be processed with shifted decision boundaries. -/
namespace Delegation.Symmetric
open First Thresholds

variable {n d b : Nat} {xs ys bs rs : List Nat} {K : Keys} {x y : Run} {A : Type}

def after : List Nat → Keys → Run → Keys
  | [],K,_ => K
  | i::is,K,x => after is (subtask K (x i)) x

def shifted (f : Nat → A) (bs : List Nat) (x : Run) := fun j => f (j+tally bs x)

theorem answers_equal (h : On bs x y) (K : Keys) : after bs K x = after bs K y := by
  induction bs generalizing K with
  | nil => rfl
  | cons i is ih =>
    rw [after,after,h i List.mem_cons_self]
    exact ih (fun j m => h j (List.mem_cons_of_mem _ m)) _

theorem tallies (h : On bs x y) : tally bs x = tally bs y :=
  congrArg List.length (List.filter_congr h)

theorem after_shift (bs : List Nat) (K : Keys) (x : Run) (j : Nat) :
    after bs K x j = K (j+tally bs x) := by
  induction bs generalizing K with
  | nil => simp [after,tally]
  | cons i is ih =>
    rw [after,ih]
    cases h : x i <;> simp [tally,List.filter_cons,h,subtask,Thresholds.lower,Nat.add_assoc]

theorem shift_edges {f : Nat → A} (e : Changes f K) (bs : List Nat) (x : Run) :
    Changes (shifted f bs x) (after bs K x) := by
  intro j
  rw [after_shift,show j+1+tally bs x = j+tally bs x+1 by omega,e]
  simp only [shifted]
  rw [show j+1+tally bs x = j+tally bs x+1 by omega]

theorem stays_off (off : active (bs.length+rs.length) K = false) (x : Run) :
    active rs.length (after bs K x) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,l,u,m⟩ := active_iff.mp h
  rw [after_shift] at m
  have b : tally bs x ≤ bs.length := List.length_filter_le _ _
  have bad := (active_iff (K := K) (n := bs.length+rs.length)).mpr
    ⟨_,by omega,by omega,m⟩
  simp [off] at bad

def Ready (d : Nat) (xs : List Nat) (K : Keys) :=
  d = 0 → active xs.length K = false

theorem remaining (h : b = width (d+1) xs.length K) (x : Run) :
    Ready d (xs.drop b) (after (xs.take b) K x) := by
  intro zero
  subst d
  rw [last] at h
  cases on : active xs.length K
  · apply stays_off
    rwa [← List.length_append,List.take_append_drop]
  · simp [on] at h
    simp [h,active]

theorem tally_split (xs : List Nat) (b : Nat) (x : Run) :
    tally xs x = tally (xs.drop b) x + tally (xs.take b) x := by
  have h := List.filter_append (p := x) (xs.take b) (xs.drop b)
  rw [List.take_append_drop] at h
  rw [tally,h,List.length_append,Nat.add_comm]
  rfl

def operate : Nat → List Nat → Keys → Protocol Nat Bool
  | 0,_,_ => fun _ _ _ => false
  | d+1,xs,K =>
    let b := width (d+1) xs.length K
    fun r i x => match r with
    | 0 => decide (i ∈ xs.take b) && x i
    | t+1 => operate d (xs.drop b) (after (xs.take b) K x) t i x

theorem first_replies (inside : xs ⊆ List.range n) (h : b = width (d+1) xs.length K)
    {t : Nat} (same : Same (individuals n) (operate (d+1) xs K) (t+1) x y) :
    On (xs.take b) x y := by
  intro i m
  have l : i ∈ (individuals n).people := inside ((List.take_sublist _ _).subset m)
  simpa [operate,← h,m] using same 0 (Nat.zero_lt_succ _) _ l

theorem rest_replies (inside : xs ⊆ List.range n) (h : b = width (d+1) xs.length K)
    {t : Nat} (same : Same (individuals n) (operate (d+1) xs K) (t+1) x y) :
    Same (individuals n) (operate d (xs.drop b) (after (xs.take b) K x)) t x y := by
  have eq := answers_equal (first_replies inside h same) K
  intro u lt i m
  simpa only [operate,← h,← eq] using same (u+1) (by omega) i m

theorem protocol (d : Nat) (inside : xs ⊆ List.range n) (K : Keys) :
    Local (individuals n) (operate d xs K) d := by
  induction d generalizing xs K with
  | zero => exact fun _ l => (Nat.not_lt_zero _ l).elim
  | succ d ih =>
    intro t lt i m x y v old
    cases t with
    | zero => simp [operate,v i (by simp [individuals])]
    | succ t =>
      let b := width (d+1) xs.length K
      have h : b = width (d+1) xs.length K := rfl
      have eq := answers_equal (first_replies inside h old) K
      have sub := List.Subset.trans (List.drop_sublist b xs).subset inside
      have a := ih sub _ t (by omega) _ m x y v (rest_replies inside h old)
      simpa only [operate,← h,← eq] using a

end Delegation.Symmetric
