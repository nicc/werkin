import Delegation.Downstream

/-! Two precise meanings of "keep the artifact up to date", unified on
a single interface so that the difference in prices can be compared. -/
namespace Delegation.Renewal
open First Symmetric

def green (j : Nat) := decide (j = 0)

theorem color (n : Nat) (x : Run) : green (tally (List.range n) x) = binary n x := by
  rw [Bool.eq_iff_iff,any_clear]
  simp [green,tally,List.filter_eq_nil_iff,Clear]

theorem one_use (n d c : Nat) :
    Within n green d c ↔ Can (individuals n) n d c := by
  simp only [Within,Can,Computes,Verdict,color]

theorem different_requirements (n c : Nat) :
    (Later n green 2 c ↔ First.minimum 2 n ≤ c) ∧
    (Possible n (binary n) c ↔ minimum n ≤ c) :=
  ⟨(no_premium n green (by decide) c).trans
    ((one_use n 2 c).trans (singleton_law _ _ _ (by decide))), solve n c⟩

theorem arbitrary_gap (t : Nat) :
    ∃ n k, Later n green 2 (2^k) ∧ ¬ Possible n (binary n) (2^(k+t)) := by
  obtain ⟨n,k,h,f⟩ := unbounded t
  exact ⟨n,k,(no_premium _ _ (by decide) _).mpr ((one_use _ _ _).mpr h),f⟩

end Delegation.Renewal
