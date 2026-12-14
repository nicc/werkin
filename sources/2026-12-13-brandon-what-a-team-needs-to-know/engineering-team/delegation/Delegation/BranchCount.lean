import Delegation.Burst

/-! Count public records by their first departure from the all-clear branch. -/
namespace Delegation.First

def fee (b : Nat) := 2^b - 1

def records (bs : List Nat) := (bs.map fee).sum

variable {I M : Type} {s : Staff I} {p : Protocol I M}
  {d t n : Nat} {xs : List Nat}

def casesOf (xs : List Nat) := (nonempty xs).map pattern

theorem branches (loc : Local s p d) (pack : Packing s n xs)
    (quiet : Quiet s p t xs) (lt : t < d) (active : Burst s p t xs) :
    (casesOf xs).Pairwise (Different s p d) ∧
    ∀ x, x ∈ casesOf xs → Same s p t x ok ∧ Different s p (t+1) x ok := by
  constructor
  · apply List.pairwise_map.mpr
    apply ((patterns pack.unique).sublist (List.erase_sublist (a := []))).imp_of_mem
    intro ys zs sy sz apart eq
    exact visible loc pack quiet lt active (among sy) (among sz) apart (restrict eq lt)
  · intro x m
    obtain ⟨ys,h,rfl⟩ := List.mem_map.mp m
    refine ⟨silence loc pack quiet (Nat.le_of_lt lt) (among h),?_⟩
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (actual pack.unique h)
    have apart : Apart ys [] := fun a => List.not_mem_nil ((a i).mp hi)
    have none : pattern [] = ok := by funext j; simp [pattern,ok]
    rw [← none]
    exact visible loc pack quiet lt active (among h) (List.nil_subset _) apart

theorem branch_count (loc : Local s p d) (v : Verdict s p d n)
    (pack : Packing s n xs) (quiet : Quiet s p t xs) {f : Nat} (time : t+f = d) :
    ∃ bs : List Nat, bs.length = f ∧ bs.sum = xs.length ∧
      ∃ runs : List Run, runs.length = 1+records bs ∧ runs.Pairwise (Different s p d) ∧
        ∀ y, y ∈ runs → Same s p t y ok := by
  classical
  induction f generalizing t xs with
  | zero =>
    have eq : t = d := by omega
    subst t
    have nil : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j m
      exact flip_found v (pack.bound j m) (quiet j m)
    exact ⟨[],rfl,by simp [nil],[ok],rfl,by simp,by
      intro y h
      rw [List.mem_singleton.mp h]
      exact refl _ _ _ _⟩
  | succ f ih =>
    let hold := fun j => decide (Same s p (t+1) (pattern [j]) ok)
    let active := fun j => !hold j
    have lt : t < d := by omega
    have next : Quiet s p (t+1) (xs.filter hold) :=
      fun j m => of_decide_eq_true (List.mem_filter.mp m).2
    obtain ⟨bs,len,cnt,runs,num,dist,still⟩ :=
      ih (smaller pack hold) next (by omega)
    have earlier : Quiet s p t (xs.filter active) :=
      fun j m => quiet j (List.mem_filter.mp m).1
    have now : Burst s p t (xs.filter active) := by
      intro j m
      simpa [active,hold,Different] using (List.mem_filter.mp m).2
    obtain ⟨head,profiles⟩ := branches loc (smaller pack active) earlier lt now
    refine ⟨(xs.filter active).length :: bs,by simp [len],?_,
      casesOf (xs.filter active) ++ runs,?_,?_,?_⟩
    · rw [List.sum_cons,cnt]
      exact Counting.split_length hold xs
    · rw [List.length_append,num,casesOf,List.length_map,variations]
      simp only [records,List.map_cons,List.sum_cons,fee]
      omega
    · refine List.pairwise_append.mpr ⟨head,dist,?_⟩
      intro x mx y my same
      exact (profiles x mx).2 (chain (restrict same lt) (still _ my))
    · intro y mem
      rcases List.mem_append.mp mem with h|h
      · exact (profiles _ h).1
      · exact restrict (still _ h) (Nat.le_succ _)

theorem lower (loc : Local s p d) (v : Verdict s p d n)
    (pack : Packing s n xs) {c : Nat} (lim : Limit s p d c) :
    ∃ bs : List Nat, bs.length = d ∧ bs.sum = xs.length ∧ 1 + records bs ≤ c := by
  have q : Quiet s p 0 xs := fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim
  obtain ⟨bs,len,cnt,runs,num,dist,_⟩ := branch_count loc v pack q (Nat.zero_add d)
  exact ⟨bs,len,cnt,num ▸ lim runs dist⟩

end Delegation.First
