import Delegation.Notice

/-!
Idle or counting down from the last confirmed notice. No bound on
the number of cycles with losses. One surviving notice in each suffices.
-/
namespace Delegation.Notice

variable {n r m : Nat} {w : Wave}

def idle (room : r+1 ≤ m) : Fin m := ⟨0,by omega⟩

def countdown (room : r+1 ≤ m) : Device (Fin m) where
  act i
    | none => decide (i.val = 1)
    | some j => decide (j = 0)
  next i
    | none => ⟨i.val-1,by omega⟩
    | some j => ⟨min j r,by omega⟩

theorem tracking (room : r+1 ≤ m) (valid : Legal r w) (i : Nat) :
    ((run (countdown room) (idle room) w i).val = 0 ∧ ∀ j, j < i → w j = none) ∨
      (run (countdown room) (idle room) w i).val = r+1-i := by
  induction i with
  | zero => exact .inl ⟨rfl,fun j h => by omega⟩
  | succ i ih =>
    rw [run]
    rcases valid.1 i with miss|⟨hi,notice⟩
    · rw [miss]
      rcases ih with ⟨empty,all⟩|correct
      · refine .inl ⟨?_,?_⟩
        · simp [countdown] at empty ⊢
          omega
        · intro j lt
          by_cases e : j = i
          · exact e ▸ miss
          · exact all j (by omega)
      · right
        change (run (countdown room) (idle room) w i).val - 1 = _
        omega
    · rw [notice]
      right
      change min (r-i) r = _
      omega

theorem cycle_ok (room : r+1 ≤ m) (n : Nat) : Works n r (countdown room) (idle room) := by
  intro w valid i _
  rcases valid.1 i with miss|⟨hi,present⟩
  · rw [miss]
    change decide ((run (countdown room) (idle room) w i).val = 1) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rcases tracking room valid i with ⟨empty,noneYet⟩|eq
    · have ne : i ≠ r := by
        intro same
        obtain ⟨j,le,notice⟩ := valid.2
        by_cases e : j = i
        · subst j
          rw [miss] at notice
          contradiction
        · rw [noneYet _ (by omega)] at notice
          contradiction
      omega
    · omega
  · rw [present]
    change decide (r-i=0) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem ready (room : r+1 ≤ m) (le : r ≤ n) (valid : Legal r w) :
    run (countdown room) (idle room) w (n+1) = idle room := by
  apply Fin.ext
  change _ = 0
  rcases tracking room valid (n+1) with h|e
  · exact h.1
  · omega

theorem always (room : r+1 ≤ m) (le : r ≤ n) :
    Always n r (countdown room) (idle room) := by
  intro schedule valid j i hi
  have atStart : laps n (countdown room) (idle room) schedule j = idle room := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [laps,ih]
      exact ready room le (valid j)
  rw [atStart]
  exact cycle_ok room n _ (valid j) i hi

theorem exact (le : r ≤ n) (m : Nat) :
    (∃ a : Device (Fin m), ∃ s, Always n r a s) ↔ r+1 ≤ m := by
  constructor
  · rintro ⟨_,_,h⟩
    exact bound h le
  · exact fun room => ⟨_,_,always room le⟩

end Delegation.Notice
