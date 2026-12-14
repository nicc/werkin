import Delegation.Scatter

/-!
If b independent single-flag failures first cause a public change in
the same round, all 2^b combinations are distinguished in that round.
-/
namespace Delegation.First

variable {I M : Type} {s : Staff I} {p : Protocol I M}
  {d t n : Nat} {xs ys zs : List Nat}

theorem tells (loc : Local s p d) (pack : Packing s n xs)
    (quiet : Quiet s p t xs) (lt : t < d) (sy : ys ⊆ xs) (sz : zs ⊆ xs)
    (equal : Same s p (t+1) (pattern ys) (pattern zs))
    {j : Nat} (y : j ∈ ys) (z : j ∉ zs) :
    Same s p (t+1) (pattern [j]) ok := by
  have q := quiet j (sy y)
  intro r hr i m
  by_cases old : r < t
  · exact q _ old _ m
  have e : r = t := by omega
  subst r
  cases v : s.view i j
  · refine loc _ lt _ m _ _ ?_ q
    intro k see
    have ne : k ≠ j := by rintro rfl; simp [v] at see
    simp [pattern,ok,ne]
  · have left := one_flag pack m (sy y) v sy
    have right := one_flag pack m (sy y) v sz
    rw [if_pos y] at left
    rw [if_neg z] at right
    have le := Nat.le_of_lt lt
    have a := loc _ lt _ m _ _ left (chain (silence loc pack quiet le sy) (sym q))
    have b := loc _ lt _ m _ _ right (silence loc pack quiet le sz)
    exact a.symm.trans ((equal _ hr _ m).trans b)

def Apart (xs ys : List Nat) := ¬ (∀ i, i ∈ xs ↔ i ∈ ys)

theorem patterns (clean : xs.Nodup) : (Experiment.subsets xs).Pairwise Apart := by
  induction xs with
  | nil => simp [Experiment.subsets]
  | cons a xs ih =>
    obtain ⟨miss,ok⟩ := List.nodup_cons.mp clean
    rw [Experiment.subsets]
    refine List.pairwise_append.mpr ⟨ih ok,List.pairwise_map.mpr ?_,?_⟩
    · apply (ih ok).imp_of_mem
      intro b c mb mc diff eq
      apply diff
      intro j
      by_cases e : j = a
      · subst j
        have lb : a ∉ b := fun h => miss ((Subset.generated mb).subset h)
        have lc : a ∉ c := fun h => miss ((Subset.generated mc).subset h)
        simp [lb,lc]
      · simpa [e] using eq j
    · intro b mb c mc eq
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp mc
      exact miss ((Subset.generated mb).subset ((eq a).mpr List.mem_cons_self))

def nonempty (xs : List Nat) := (Experiment.subsets xs).erase []

theorem variations (xs : List Nat) : (nonempty xs).length = 2^xs.length - 1 := by
  have m : [] ∈ Experiment.subsets xs := by
    induction xs with
    | nil => simp [Experiment.subsets]
    | cons x xs ih => exact List.mem_append.mpr (Or.inl ih)
  rw [nonempty,List.length_erase_of_mem m,Experiment.count]

theorem among (m : ys ∈ nonempty xs) : ys ⊆ xs :=
  (Subset.generated (List.erase_subset m)).subset

theorem actual (clean : xs.Nodup) (m : ys ∈ nonempty xs) : ys ≠ [] := by
  have no := (patterns clean).imp (S := Ne) fun {a b} apart eq =>
    apart (by subst b; exact fun _ => Iff.rfl)
  rintro rfl
  exact (show (Experiment.subsets xs).Nodup from no).not_mem_erase m

def Burst (s : Staff I) (p : Protocol I M) (t : Nat) (xs : List Nat) :=
  ∀ i, i ∈ xs → Different s p (t+1) (pattern [i]) ok

theorem visible (loc : Local s p d) (pack : Packing s n xs)
    (quiet : Quiet s p t xs) (lt : t < d) (active : Burst s p t xs)
    (sy : ys ⊆ xs) (sz : zs ⊆ xs) (diff : Apart ys zs) :
    Different s p (t+1) (pattern ys) (pattern zs) := by
  intro eq
  apply diff
  intro j
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun ne => active _ (sy h) (tells loc pack quiet lt sy sz eq h ne)
  · intro h
    apply Classical.byContradiction
    exact fun ne => active _ (sz h) (tells loc pack quiet lt sz sy (sym eq) h ne)

end Delegation.First
