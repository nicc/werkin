import Delegation.CountReplies

/-! The proposed action really is a distributed protocol with exactly
the optimal number of distinct transcripts at a positive deadline. -/
namespace Delegation.Symmetric
open First Thresholds

variable {xs bs : List Nat} {K : Keys} {n b t d : Nat} {A : Type} {f : Nat → A}
  {x y : Run} {M : Type}

theorem broadcast (h : b = width (d+1) xs.length K)
    (on : On (xs.take b) x y)
    (rest : Same (individuals n) (operate d (xs.drop b) (after (xs.take b) K x)) t x y) :
    Same (individuals n) (operate (d+1) xs K) (t+1) x y := by
  intro r l i m
  cases r with
  | zero =>
    by_cases a : i ∈ xs.take b
    · simp [operate,← h,on i a]
    · simp [operate,← h,a]
  | succ r =>
    have eq := answers_equal on K
    simpa only [operate,← h,← eq] using rest r (Nat.lt_of_succ_lt_succ l) i m

theorem collect (r : Keys → Protocol Nat M) (price : Keys → Nat)
    (lim : ∀ J, Limit (individuals n) (r J) d (price J))
    {runs : List Run}
    (diff : runs.Pairwise (fun x y => On bs x y →
      Different (individuals n) (r (after bs K x)) d x y)) :
    runs.length ≤ fan bs.length K price := by
  induction bs generalizing runs K with
  | nil =>
    apply lim
    exact diff.imp fun {_ _} h => h (by simp [On])
  | cons i bs ih =>
    let high := fun z : Run => z i
    have side (b : Bool) (test : Run → Bool) (eq : ∀ z, test z = true → z i = b) :
        (runs.filter test).length ≤ fan bs.length (subtask K b) price := by
      apply ih
      apply (diff.filter test).imp_of_mem
      intro a c ma mc h same
      have va := eq a (List.mem_filter.mp ma).2
      have vc := eq c (List.mem_filter.mp mc).2
      have on : On (i::bs) a c := by
        intro j m
        rcases List.mem_cons.mp m with rfl|mem
        · exact va.trans vc.symm
        · exact same _ mem
      simpa only [after,va] using h on
    have no := side false (fun x => !high x) (by simp [high])
    have yes := side true high (fun _ h => h)
    rw [← Counting.split_length high runs,List.length_cons,fan]
    exact Nat.add_le_add no yes

theorem price_ok (d : Nat) (xs : List Nat) (K : Keys) (n : Nat) :
    Limit (individuals n) (operate d xs K) d (cost d xs.length K) := by
  induction d generalizing xs K with
  | zero =>
    intro runs h
    apply Counting.same_label ()
    exact h.imp (fun {_ _} ne _ => ne (fun _ l => (Nat.not_lt_zero _ l).elim))
  | succ d ih =>
    intro runs h
    obtain ⟨le,eq⟩ := valid d xs.length K
    let b := width (d+1) xs.length K
    have size : (xs.take b).length = b := by rw [List.length_take,Nat.min_eq_left le]
    have key : cost (d+1) xs.length K = fan (xs.take b).length K (cost d (xs.drop b).length) := by
      rw [size,List.length_drop]
      exact eq
    rw [key]
    apply collect (operate d (xs.drop b)) _ (ih _)
    apply h.imp
    exact fun {_ _} ne same eq' => ne (broadcast rfl same eq')

theorem correct (d : Nat) (inside : xs ⊆ List.range n) (e : Changes f K)
    (ok : Ready d xs K)
    (same : Same (individuals n) (operate d xs K) d x y) : f (tally xs x) = f (tally xs y) := by
  induction d generalizing xs f K with
  | zero =>
    exact flat e (Bool.eq_false_iff.mp (ok rfl)) (List.length_filter_le _ _) (List.length_filter_le _ _)
  | succ d ih =>
    let b := width (d+1) xs.length K
    have eq : b = width (d+1) xs.length K := rfl
    have left := first_replies inside eq same
    have sub := List.Subset.trans (List.drop_sublist b xs).subset inside
    have right := ih sub (shift_edges e _ x) (remaining eq x) (rest_replies inside eq same)
    rw [tally_split xs b x,tally_split xs b y,← tallies left]
    exact right

theorem optimal {c : Nat} (e : Changes f K) (n : Nat) (pos : 0 < d) :
    Within n f d c ↔ cost d n K ≤ c := by
  constructor
  · rintro ⟨M,p,loc,v,lim⟩
    have solved : SolvesSlice p n d (List.range n) ok f := fun x y _ _ => v _ _
    obtain ⟨zs,le,dist,_⟩ := count_lower (A := A) loc (Nat.zero_add _) List.nodup_range e solved
      (fun _ _ _ _ _ l => (Nat.not_lt_zero _ l).elim)
    rw [List.length_range] at le
    exact Nat.le_trans le (lim zs dist)
  · intro le
    have inside : List.range n ⊆ List.range n := fun _ h => h
    have ok : Ready d (List.range n) K := fun zero => (Nat.ne_of_gt pos zero).elim
    refine ⟨Bool,_,protocol d inside K,fun _ _ => correct _ inside e ok,?_⟩
    intro xs h
    have b := price_ok _ _ _ _ _ h
    rw [List.length_range] at b
    exact Nat.le_trans b le

end Delegation.Symmetric
