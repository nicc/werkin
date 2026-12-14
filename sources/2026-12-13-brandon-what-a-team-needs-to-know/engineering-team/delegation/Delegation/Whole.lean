import Delegation.Coarea

/-! Lift an installed verdict to any positive denominator and round a
feasible fractional repair back, exactly preserving the budget bound. -/
namespace Delegation.CommonDecision
open Load Sums
variable {X I : Type} {d k : Nat} {j : Job X I} {p : X → Bool}

def base (d : Nat) (j : Job X I) (p : X → Bool) (e : I) :=
  if (j.cell e).any p then d else 0

def lift (d : Nat) (ok : Allowed j p) : Levels j d where
  value x := if p x then d else 0
  lo e := if mixed j p e then 0 else base d j p e
  hi e := if mixed j p e then d else base d j p e
  bounded _ := by split <;> omega
  yes x h := by simp [ok.1.1 x h]
  no x h := by simp [ok.1.2 x h]
  box e _ := by unfold base; (repeat' split) <;> omega
  inside e _ x inE := by
    cases h : mixed j p e
    · have a : (j.cell e).any p = p x := by
        rw [Bool.eq_iff_iff,List.any_eq_true]
        constructor
        · rintro ⟨y,inY,hit⟩
          apply Classical.byContradiction
          intro no
          have clash := (mixed_iff j p e).mpr
            ⟨x,inE,y,inY,fun eq => no (eq.trans hit)⟩
          simp [h] at clash
        · exact fun yes => ⟨x,inE,yes⟩
      simp [base,a]
    · cases p x <;> simp
  fixed e m locked := by
    have no : mixed j p e ≠ true := fun h => Bool.false_ne_true (locked.symm.trans (ok.2 e m h))
    simp [no]

theorem charge (d : Nat) (ok : Allowed j p) : rent (lift d ok) = d * bill j p := by
  unfold rent bill spend
  rw [← Sums.left]
  apply Sums.congr
  intro i _
  cases m : mixed j p i <;> simp [lift,m,Nat.mul_comm]

theorem exact_relaxation (j : Job X I) (k : Nat) (pos : 0 < d) :
    Install j k ↔ ∃ s : Levels j d, rent s ≤ d*k := by
  rw [minimize]
  constructor
  · rintro ⟨p,ok,le⟩
    exact ⟨lift d ok,by rw [charge]; exact Nat.mul_le_mul_left d le⟩
  · rintro ⟨s,lim⟩
    obtain ⟨t,_,ok,le⟩ := rounding s pos
    exact ⟨_,ok,Nat.le_of_mul_le_mul_left (Nat.le_trans le lim) pos⟩

end Delegation.CommonDecision
