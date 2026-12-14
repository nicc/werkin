import Std

/-! A bounded optimizer. Its witness can be used to install policies. -/
namespace Delegation

/-- Value first, selected index second. Ties go to the earliest choice. -/
def greatest (f : Nat → Nat) : Nat → Nat × Nat
  | 0 => (f 0,0)
  | n+1 => let old := greatest f n
           if old.1 < f (n+1) then (f (n+1),n+1) else old

theorem greatest_spec (f : Nat → Nat) (n : Nat) :
    (greatest f n).2 ≤ n ∧ (greatest f n).1 = f (greatest f n).2 ∧
    ∀ j, j ≤ n → f j ≤ (greatest f n).1 := by
  induction n with
  | zero => simp [greatest]
  | succ n ih =>
    rw [greatest]
    split
    · refine ⟨Nat.le_refl _,rfl,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · exact Nat.le_refl _
      · have : f j ≤ (greatest f n).1 := ih.2.2 j (by omega)
        dsimp only
        omega
    · refine ⟨Nat.le.step ih.1,ih.2.1,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · omega
      · exact ih.2.2 _ (by omega)

theorem greatest_mono {f g : Nat → Nat} (n : Nat) (le : ∀ j, j ≤ n → f j ≤ g j) :
    (greatest f n).1 ≤ (greatest g n).1 := by
  have h := greatest_spec f n
  rw [h.2.1]
  exact Nat.le_trans (le _ h.1) ((greatest_spec g n).2.2 _ h.1)

end Delegation
