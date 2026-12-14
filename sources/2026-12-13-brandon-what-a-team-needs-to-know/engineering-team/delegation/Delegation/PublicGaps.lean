import Delegation.PublicPause

/-! Track the longest stretch of unchanged counts while one flag is fixed. -/
namespace Delegation.Symmetric
open First Thresholds Gap

variable {n g : Nat} {K : Keys}

theorem pass_gap (long : Largest (n+1) K g) (small : g < n) :
    ∃ b, Largest n (subtask K b) g := by
  obtain ⟨⟨p,h,miss⟩,no⟩ := long
  cases p with
  | zero => exact ⟨false,⟨0,by omega,miss⟩,fun h => no (Gap.lift h)⟩
  | succ p =>
    exact ⟨true,⟨p,by omega,fun i l r => miss (i+1) (by omega) (by omega)⟩,
      fun h => no (lift_lower h)⟩

theorem extreme (long : Largest (n+1) K n) (pos : 0 < n) :
    ∃ b, active n (subtask K (!b)) = false ∧ Largest n (subtask K b) (n-1) := by
  obtain ⟨⟨p,h,miss⟩,no⟩ := long
  have on := Gap.live no (Nat.lt_succ_self _)
  obtain ⟨k,lo,hi,hit⟩ := active_iff.mp on
  have ne : ¬ (p < k ∧ k ≤ p+n) :=
    fun ⟨l,r⟩ => Bool.false_ne_true ((miss k l r).symm.trans hit)
  rcases show p = 0 ∨ p = 1 by omega with e|e
  · subst p
    have off : Hole n K n := ⟨0,by omega,miss⟩
    refine ⟨true,Bool.eq_false_iff.mpr (inactive off),⟨0,by omega,?_⟩,?_⟩
    · intro i l r
      exact miss (i+1) (by omega) (by omega)
    · rintro ⟨j,h,a⟩
      have e := a (k-1) (by omega) (by omega)
      change K (k-1+1) = false at e
      rw [Nat.sub_add_cancel lo,hit] at e
      contradiction
  · subst p
    have off : Hole n (Thresholds.lower K) n :=
      ⟨0,by omega,fun i l r => miss (i+1) (by omega) (by omega)⟩
    refine ⟨false,Bool.eq_false_iff.mpr (inactive off),⟨1,by omega,?_⟩,?_⟩
    · intro i l r
      exact miss i l (by omega)
    · rintro ⟨j,h,a⟩
      exact Bool.false_ne_true ((a k (by omega) (by omega)).symm.trans hit)

end Delegation.Symmetric
