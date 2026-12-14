import Delegation.ConsistentAnswers

/-! A decisively correct but vanishing fraction of true replies. -/
namespace Delegation.Elimination

def votes (q : Test) := hits q 0

theorem voters (n : Nat) : ((pairs n).filter votes).length = n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,List.filter_append,List.length_append,ih]
    cases n with
    | zero => rfl
    | succ n =>
      have tail : (((List.range n).map Nat.succ).map (fun i => (i,n+1))).filter votes = [] := by
        rw [List.filter_eq_nil_iff]
        intro x mx
        obtain ⟨_,m,rfl⟩ := List.mem_map.mp mx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
        simp [votes,hits]
      rw [List.range_succ_eq_map,List.map_cons,List.filter_cons,tail]
      simp [votes,hits]

theorem right (n : Nat) (l : 2 ≤ n) : panel n (pairs n) votes = true :=
  reliable l (show 0 < n by omega) (fun _ _ m => m)

theorem minority (k n : Nat) (l : 2*k < n) (big : 2 ≤ n) :
    k * ((pairs n).filter votes).length < (pairs n).length ∧
    panel n (pairs n) votes = true := by
  refine ⟨?_,right n big⟩
  rw [voters]
  have h := Nat.mul_lt_mul_of_pos_right l (show 0 < n-1 by omega)
  rw [Nat.mul_assoc,← size] at h
  omega

theorem twelve (d : Nat) :
    ((∃ qs, Fixed 12 qs ∧ qs.length ≤ d) ↔ 66 ≤ d) ∧
    ((∃ s, Static 12 s ∧ depth s ≤ d) ↔ 17 ≤ d) ∧
    ((∃ s, Good (start 12) s ∧ depth s ≤ d) ↔ 17 ≤ d) ∧
    ((pairs 12).filter votes).length = 11 ∧ panel 12 (pairs 12) votes = true := by
  refine ⟨?_,fixed_reports _ _ (by decide),adaptive _ _ (by decide),voters 12,right _ (by decide)⟩
  rw [fixed_exact _ _ (by decide)]
  omega

end Delegation.Elimination
