import Delegation.Schedule

/-!
Two workers, integer bits, upper bound on settlement size. On a power
of two, using one fewer event per report is optimal in the long run.
This can beat using every available slot in every frame by an
unbounded number of bits.
-/
namespace Delegation.Frames
open Balances

theorem two (n d : Nat) : price 1 n ≤ d ↔ n+1 ≤ 2^d := by
  rw [cost_iff,choose_one]

theorem linear (d : Nat) : d+1 ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ]; omega

theorem strict_power (d : Nat) (large : 2 ≤ d) : d+1 < 2^d := by
  have h := linear (d-1)
  have id : d = (d-1)+1 := by omega
  have e : 2^d = 2^(d-1)*2 := by rw [← Nat.pow_succ]; exact congrArg (2^·) id
  omega

theorem staircase {a b : Nat} (le : b ≤ a) :
    a*(2^b-1) ≤ b*(2^a-1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    by_cases eq : b = a+1
    · subst b; exact Nat.le_refl _
    have prior := ih (by omega)
    have inc : 2^b - 1 ≤ b * 2^a := by
      by_cases zero : b = 0
      · simp [zero]
      have h := Counting.two_mono (show b ≤ a by omega)
      have ge := Nat.mul_le_mul_right (2^a) (show 1 ≤ b by omega)
      rw [Nat.one_mul] at ge; omega
    rw [Nat.succ_mul,show 2^(a+1)-1 = 2^a-1 + 2^a by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos a; omega,Nat.mul_add]
    exact Nat.add_le_add prior inc

theorem endpoints (d : Nat) :
    price 1 (2^d-1) = d ∧ price 1 (2^d) = d+1 := by
  have pos := Nat.two_pow_pos d
  constructor
  · have p := (two (2^d-1) d).mpr (by omega)
    have ge := (two (2^d-1) _).mp (Nat.le_refl _)
    rw [Nat.sub_add_cancel pos] at ge
    exact Nat.le_antisymm p (Counting.two_reflect ge)
  · have p := (two (2^d) (d+1)).mpr (by rw [Nat.pow_succ]; omega)
    have ge : ¬price 1 (2^d) ≤ d := by rw [two]; omega
    omega

theorem supporting (d : Nat) :
    Rate 1 (2^d) d (2^d-1) := by
  intro n _ le
  by_cases eq : n = 2^d
  · subst n
    rw [(endpoints d).2,Nat.mul_succ,Nat.mul_comm (2^d-1),Nat.mul_sub,Nat.mul_one]
    have := linear d
    have e : d ≤ d*2^d := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  · have high := (two n d).mpr (by omega)
    have low := (two n _).mp (Nat.le_refl _)
    have s := staircase high
    rw [Nat.mul_comm (2^d-1)]
    exact Nat.le_trans (Nat.mul_le_mul_left d (by omega)) s

theorem efficient {d : Nat} (pos : 0 < d) (m bits : Nat) :
    Possible 1 (2^d) (m*(2^d-1)) bits (zero _) ↔ m*d ≤ bits := by
  have h : Rate 1 (2^d) (price 1 (2^d-1)) (2^d-1) := by
    rw [(endpoints d).1]; exact supporting d
  have := linear d
  rw [optimal_cycles m (by omega) (by omega) h,(endpoints d).1]

theorem saving {d : Nat} (big : 2 ≤ d) (m : Nat) :
    (m*2^d)*d + m ≤ (m*(2^d-1))*(d+1) := by
  rw [Nat.mul_assoc,← Nat.mul_succ m,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_succ,Nat.sub_mul,Nat.one_mul]
  have := strict_power d big
  have ge : d ≤ 2^d*d := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

theorem four (m bits : Nat) :
    Possible 1 4 (m*3) bits (zero _) ↔ m*2 ≤ bits :=
  efficient (d := 2) (by decide) _ _

theorem sixty_four :
    fastChoose (64+3) 3 = 47905 ∧ price 3 64 = 16 ∧ 64 * price 3 1 = 128 := by
  have m (n : Nat) (b : Nat) (lo : 2^b < fastChoose (n+3) 3)
      (hi : fastChoose (n+3) 3 ≤ 2^(b+1)) : price 3 n = b+1 := by
    have l : ¬ price 3 n ≤ b := by rw [price,digits_iff]; omega
    have u : price 3 n ≤ b+1 := by rw [price,digits_iff]; exact hi
    omega
  exact ⟨by decide,m 64 15 (by decide) (by decide),by rw [m 1 1 (by decide) (by decide)]⟩

end Delegation.Frames
