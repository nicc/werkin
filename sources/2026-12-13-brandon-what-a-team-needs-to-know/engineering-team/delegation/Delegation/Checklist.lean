import Delegation.RobustReview

/-!
For the same one-fault problem every fixed checklist needs all pairs.
A simple decoder still succeeds when only n−1 of the n(n−1)/2 tests
return true and the true verdict is true.
-/
namespace Delegation.Elimination

def norm (q : Test) : Test := (min q.1 q.2,max q.1 q.2)
def pairs : Nat → List Test
  | 0 => []
  | n+1 => pairs n ++ (List.range n).map (fun i => (i,n))

def Verified (qs : List Test) (i : Nat) (v : Bool) (out : Test → Bool) :=
  ∀ q, q ∈ qs → hits q i = true → out q = v

def Fixed (n : Nat) (qs : List Test) :=
  ∃ decode : (Test → Bool) → Bool, ∀ i, i < n → ∀ v a b, Verified qs i v a →
    (∀ q, q ∈ qs → b q = a q) → decode b = v

def panel (n : Nat) (qs : List Test) (out : Test → Bool) :=
  (List.range n).any fun i => qs.all fun q => !hits q i || out q

variable {n i j : Nat} {q : Test} {qs : List Test} {v : Bool} {out : Test → Bool}

theorem listed : q ∈ pairs n ↔ q.1 < q.2 ∧ q.2 < n := by
  rcases q with ⟨i,j⟩
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    simp only [pairs,List.mem_append,List.mem_map,List.mem_range,Prod.mk.injEq,ih]
    constructor
    · rintro (h|⟨k,l,rfl,rfl⟩) <;> omega
    · rintro ⟨l,h⟩
      by_cases a : j = n
      · exact .inr ⟨i,by omega,rfl,a.symm⟩
      · exact .inl ⟨l,by omega⟩

theorem different (n : Nat) : (pairs n).Nodup := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [pairs]
    apply List.pairwise_append.mpr
    have m : (List.range n).Nodup := List.nodup_range
    refine ⟨ih,List.pairwise_map.mpr (m.imp fun a h => a (congrArg Prod.fst h)),?_⟩
    intro q mq r mr eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mr
    have h := (listed.mp mq).2
    rw [eq] at h
    exact Nat.lt_irrefl _ h

theorem size (n : Nat) : 2*(pairs n).length = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,List.length_append,List.length_map,List.length_range,Nat.mul_add,ih,
      Nat.add_sub_cancel,Nat.succ_mul n]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.add_sub_cancel,Nat.mul_succ (n+1)]
      omega

theorem detects (h : Fixed n qs) (a : i < n) (b : j < n) :
    ∃ q, q ∈ qs ∧ hits q i = true ∧ hits q j = true := by
  obtain ⟨dec,ok⟩ := h
  apply Classical.byContradiction
  intro none
  let vals := fun q => hits q i
  have yes := ok i a true vals vals (fun _ _ m => m) (fun _ _ => rfl)
  have no := ok j b false vals vals (fun q m t => Bool.eq_false_iff.mpr
    (fun s => none ⟨q,m,s,t⟩)) (fun _ _ => rfl)
  exact Bool.false_ne_true (no.symm.trans yes)

theorem checklist_bound (h : Fixed n qs) : (pairs n).length ≤ qs.length := by
  rw [← show (qs.map norm).length = qs.length from List.length_map norm]
  apply Provenance.packed (different n)
  rintro ⟨i,j⟩ m
  have ⟨l,r⟩ := listed.mp m
  change i < j at l
  change j < n at r
  obtain ⟨⟨x,y⟩,inQ,u,v⟩ := detects h (by omega : i < n) r
  refine List.mem_map.mpr ⟨_,inQ,?_⟩
  simp [hits] at u v
  simp [norm]
  omega

theorem all_pairs (l : 2 ≤ n) (a : i < n) (b : j < n) :
    ∃ q, q ∈ pairs n ∧ hits q i = true ∧ hits q j = true := by
  by_cases less : i < j
  · exact ⟨(i,j),listed.mpr ⟨less,b⟩,by simp [hits],by simp [hits]⟩
  by_cases less : j < i
  · exact ⟨(j,i),listed.mpr ⟨less,a⟩,by simp [hits],by simp [hits]⟩
  have e : i = j := by omega
  subst j
  by_cases zero : i = 0
  · subst i
    exact ⟨(0,1),listed.mpr ⟨by decide,l⟩,by decide,by decide⟩
  exact ⟨(0,i),listed.mpr ⟨by change 0 < i; omega,a⟩,by simp [hits],by simp [hits]⟩

theorem panel_true : panel n qs out = true ↔
    ∃ i, i < n ∧ Verified qs i true out := by
  simp only [panel,List.any_eq_true,List.mem_range,List.all_eq_true]
  unfold Verified
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  cases hits q i <;> simp

theorem reliable (l : 2 ≤ n) (hi : i < n) (g : Verified (pairs n) i v out) :
    panel n (pairs n) out = v := by
  cases v with
  | true => exact panel_true.mpr ⟨i,hi,g⟩
  | false =>
    apply Bool.eq_false_iff.mpr
    intro t
    obtain ⟨j,hj,a⟩ := panel_true.mp t
    obtain ⟨q,m,x,y⟩ := all_pairs l hi hj
    exact Bool.false_ne_true ((g q m x).symm.trans (a q m y))

theorem fixed_upper (n : Nat) (l : 2 ≤ n) : Fixed n (pairs n) :=
  ⟨panel n (pairs n),fun _ h _ _ _ g eq =>
    reliable l h (fun q m a => (eq q m).trans (g q m a))⟩

theorem fixed_exact (n d : Nat) (l : 2 ≤ n) :
    (∃ qs, Fixed n qs ∧ qs.length ≤ d) ↔ n*(n-1) ≤ 2*d := by
  rw [← size]
  exact ⟨fun ⟨_,h,e⟩ => Nat.mul_le_mul_left _ (Nat.le_trans (checklist_bound h) e),
    fun h => ⟨_,fixed_upper _ l,by omega⟩⟩

end Delegation.Elimination
