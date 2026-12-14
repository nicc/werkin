import Delegation.Refresh

/-! The best first batch can be found by a single monotone comparison.
Residual size is the first argument, already scheduled size the second. -/
namespace Delegation.Renewal
open First
variable {n r b j : Nat}

def enough (r b : Nat) := (r+2)*2^r ≤ 2^(b+1)
instance (r b : Nat) : Decidable (enough r b) := by unfold enough; infer_instance

theorem twice (r b : Nat) :
    2 * bill r b = 2^(max b r + 1) + min b r * 2^r := by
  unfold bill
  rw [Nat.left_distrib,← Nat.mul_assoc,Nat.pow_succ,Nat.mul_comm 2 (2^max b r)]
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.pow_succ 2 r,Nat.mul_assoc,Nat.mul_comm 2,← Nat.mul_assoc]

theorem crossing (r b : Nat) : bill (r+1) b ≤ bill r (b+1) ↔ enough r b := by
  unfold enough
  have a := twice (r+1) b
  have z := twice r (b+1)
  rw [Nat.add_mul]
  rcases Nat.lt_trichotomy b r with l|l|l
  · rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega)] at a
    rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega)] at z
    rw [Nat.pow_succ 2 (r+1),Nat.pow_succ 2 r,← Nat.mul_assoc b] at a
    rw [Nat.pow_succ 2 r,Nat.succ_mul b] at z
    have lo := Counting.two_mono l
    have pos := Nat.two_pow_pos r
    omega
  · subst b
    rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega),Nat.pow_succ 2 r,
      ← Nat.mul_assoc r] at a
    rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)] at z
    rw [Nat.pow_succ]
    omega
  · rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega),Nat.succ_mul r,Nat.pow_succ 2 r,
      ← Nat.mul_assoc r] at a
    rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega),Nat.pow_succ 2 (b+1)] at z
    omega

theorem later (h : enough (r+1) b) : enough r (b+1) := by
  unfold enough at *
  exact Nat.le_trans (Nat.mul_le_mul (by omega : r+2 ≤ r+1+2)
    (Counting.two_mono (Nat.le_succ _))) (Nat.le_trans h (Counting.two_mono (Nat.le_succ _)))

def choose : Nat → Nat → Nat
  | 0,b => b
  | r+1,b => if enough r b then b else choose r (b+1)

theorem uphill (h : enough r b) (l : b ≤ j) (m : j ≤ r+1+b) :
    bill (r+1) b ≤ bill (r+1+b-j) j := by
  induction r generalizing b with
  | zero =>
    have rise := (crossing 0 b).mpr h
    by_cases eq : j = b
    · rw [eq,Nat.add_sub_cancel]; exact Nat.le_refl _
    rw [show j = b+1 by omega,show 0+1+b-(b+1) = 0 by omega]
    exact rise
  | succ r ih =>
    have rise := (crossing (r+1) b).mpr h
    by_cases eq : j = b
    · rw [eq,Nat.add_sub_cancel]; exact Nat.le_refl _
    have more := ih (later h) (show b+1 ≤ j by omega) (by omega)
    rw [show r+1+1+b-j = r+1+(b+1)-j by omega]
    exact Nat.le_trans rise more


theorem best (r b : Nat) :
    b ≤ choose r b ∧ choose r b ≤ r+b ∧
      ∀ j, b ≤ j → j ≤ r+b → bill (r+b-choose r b) (choose r b) ≤ bill (r+b-j) j := by
  induction r generalizing b with
  | zero =>
    rw [choose]
    exact ⟨by omega,by omega,fun j l m => by rw [show j = b by omega]; exact Nat.le_refl _⟩
  | succ r ih =>
    rw [choose]
    split
    · rename_i h
      rw [Nat.add_sub_cancel]
      exact ⟨Nat.le_refl _,by omega,fun _ => uphill h⟩
    · rename_i h
      have fall := Nat.le_of_not_ge (mt (crossing r b).mp h)
      obtain ⟨l,m,f⟩ := ih (b+1)
      rw [show r+1+b = r+(b+1) by omega]
      refine ⟨by omega,m,?_⟩
      intro j p q
      by_cases eq : j = b
      · rw [eq,show r+(b+1)-b = r+1 by omega]
        apply Nat.le_trans _ fall
        simpa using f (b+1) (Nat.le_refl _) (by omega)
      · exact f j (by omega) q

def minimum (n : Nat) := bill (n-choose n 0) (choose n 0)

theorem solve (n c : Nat) : Possible n (binary n) c ↔ minimum n ≤ c := by
  rw [frontier]
  obtain ⟨_,le,h⟩ := best n 0
  exact ⟨fun ⟨b,l,u⟩ => Nat.le_trans (h b (Nat.zero_le _) l) u,fun e => ⟨_,le,e⟩⟩

end Delegation.Renewal
