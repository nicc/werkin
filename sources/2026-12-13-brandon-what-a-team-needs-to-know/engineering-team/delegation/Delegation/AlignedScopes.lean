import Delegation.Leads

/-!
For interval views the greedy first-failure schedule gives both a cover
and an equal-size packing. This determines the exact binary-decision
tradeoff even when arbitrary additional disclosure is permitted.
-/
namespace Delegation.First

variable {I : Type} (s : Staff I) (n : Nat)

def Intervals :=
  ∀ i, i ∈ s.people → ∀ a b, a ≤ b → b < n → s.view i a = true → s.view i b = true →
    Has (s.view i) a (b+1)

theorem before_end {t : Nat} (lt : t < rounds s n) : through s n t < n :=
  Nat.lt_of_lt_of_le ((terminal _ _).2.2 _ lt) (within _ _ _)

theorem never_twice (convex : Intervals s n) {i : I} (m : i ∈ s.people)
    {t u : Nat} (lt : t < u) (small : u < rounds s n)
    (a : s.view i (through s n t) = true) (b : s.view i (through s n u) = true) : False := by
  have h := before_end _ _ small
  have v := convex i m _ _ (more _ _ (Nat.le_of_lt lt)) h a b
  have step : through s n u < through s n (t+1) := step_bound m v h
  exact Nat.not_lt_of_ge (more _ _ lt) step

theorem certificates (convex : Intervals s n) : Packing s n (starts s n) := by
  refine ⟨distinct_starts s n,?_,?_⟩
  · intro j m
    obtain ⟨t,lt,rfl⟩ := List.mem_map.mp m
    exact before_end _ _ (List.mem_range.mp lt)
  · intro i m j mj k mk a b
    obtain ⟨t,lo,rfl⟩ := List.mem_map.mp mj
    obtain ⟨u,hi,rfl⟩ := List.mem_map.mp mk
    rcases Nat.lt_trichotomy t u with h|h|h
    · exact (never_twice s n convex m h (List.mem_range.mp hi) a b).elim
    · rw [h]
    · exact (never_twice s n convex m h (List.mem_range.mp lo) b a).elim

theorem sandwich [DecidableEq I] {cs : List I} {xs : List Nat}
    (cover : Covers s n cs) (pack : Packing s n xs) (matchSize : cs.length = xs.length)
    {d c : Nat} (pos : 0 < d) : Can s n d c ↔ minimum d cs.length ≤ c := by
  constructor
  · rintro ⟨_,_,loc,v,lim⟩
    rw [matchSize]
    exact packing_bound loc v pack lim
  · exact cover_bound cover pos

theorem interval_law (convex : Intervals s n) (see : Seen s n)
    {d c : Nat} (pos : 0 < d) : Can s n d c ↔ minimum d (rounds s n) ≤ c := by
  classical
  have eq : (chosen s n).length = (starts s n).length := by
    simp [starts,headcount]
  rw [sandwich s n (coverage _ _ see) (certificates _ _ convex) eq pos,headcount]

def individuals (n : Nat) : Staff Nat :=
  ⟨List.range n,fun i j => decide (i = j)⟩

theorem singleton_law (n d c : Nat) (pos : 0 < d) :
    Can (individuals n) n d c ↔ minimum d n ≤ c := by
  have cover : Covers (individuals n) n (List.range n) :=
    ⟨fun _ h => h,fun j lt => ⟨j,List.mem_range.mpr lt,by simp [individuals]⟩⟩
  have pack : Packing (individuals n) n (List.range n) := by
    refine ⟨List.nodup_range,fun _ m => List.mem_range.mp m,?_⟩
    simp [individuals]; intros; omega
  rw [sandwich _ _ cover pack rfl pos,List.length_range]

theorem example_records (c : Nat) :
    (Can (individuals 12) 12 1 c ↔ 4096 ≤ c) ∧
    (Can (individuals 12) 12 2 c ↔ 127 ≤ c) ∧
    (Can (individuals 12) 12 3 c ↔ 46 ≤ c) ∧
    (Can (individuals 12) 12 4 c ↔ 29 ≤ c) ∧
    (Can (individuals 12) 12 12 c ↔ 13 ≤ c) :=
  ⟨singleton_law _ _ _ (by decide), singleton_law _ _ _ (by decide),
   singleton_law _ _ _ (by decide), singleton_law _ _ _ (by decide),
   singleton_law _ _ _ (by decide)⟩

end Delegation.First
