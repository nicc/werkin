import Delegation.PublicCover
import Delegation.Redundancy

/-! The price of needing one more worker in the smallest cover. -/
namespace Delegation.First

theorem price_step (k : Nat) {d : Nat} (pos : 0 < d) :
    minimum d (k+1) = minimum d k + 2^(k/d) := by
  have div := Nat.mod_add_div k d
  have rem := Nat.mod_lt k pos
  unfold minimum
  by_cases e : k%d + 1 = d
  · have exactStep : k+1 = d*(k/d+1) := by rw [Nat.mul_succ]; omega
    have div' : (k+1)/d = k/d+1 := by
      rw [exactStep,Nat.mul_div_cancel_left _ pos]
    have rem' : (k+1)%d = 0 := by rw [exactStep,Nat.mul_mod_right]
    rw [div',rem',Nat.zero_mul,Nat.add_zero]
    have inc : fee (k/d+1) = fee (k/d) + 2^(k/d) := by
      have a := Nat.two_pow_pos (k/d)
      unfold fee
      rw [Nat.pow_succ]
      omega
    have jump : d * 2^(k/d) = k%d * 2^(k/d) + 2^(k/d) := by
      rw [← Nat.succ_mul]; exact congrArg (· * 2^(k/d)) e.symm
    rw [inc,Nat.mul_add,jump]
    omega
  · have div' : (k+1)/d = k/d := by
      rw [Nat.mul_comm] at div
      exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    have h := Nat.mod_add_div (k+1) d
    rw [div'] at h
    have rem' : (k+1)%d = k%d+1 := by omega
    rw [div',rem',Nat.succ_mul]
    omega

theorem two_people {r n : Nat} (color : Nat → Nat) (h : 0 < r)
    (all : ∀ i, i < r+1 → ∃ j, j < n ∧ color j = i) :
    Least (omissions r color) n [0,1] := by
  constructor
  · constructor
    · intro i m
      apply List.mem_range.mpr
      simp at m
      omega
    · intro j _
      by_cases e : color j = 0
      · exact ⟨1,by simp,by simp [omissions,e]⟩
      · exact ⟨0,by simp,decide_eq_true e⟩
  · intro js cv
    cases js with
    | nil =>
      obtain ⟨j,l,_⟩ := all 0 (by omega)
      obtain ⟨_,m,_⟩ := cv.2 _ l
      contradiction
    | cons i is =>
      cases is with
      | nil =>
        obtain ⟨j,l,e⟩ := all i (List.mem_range.mp (cv.1 List.mem_cons_self))
        obtain ⟨k,m,v⟩ := cv.2 _ l
        simp [omissions,e,List.mem_singleton.mp m] at v
      | cons k ks => simp

theorem same_binary_frontier {r m : Nat} (hr : 0 < r) (hm : 0 < m)
    (d c : Nat) (pos : 0 < d) :
    (Can (grouped r m) ((r+1)*m) d c ↔ minimum d 2 ≤ c) ∧
    (Can (striped r) ((r+1)*m) d c ↔ minimum d 2 ≤ c) := by
  have a := two_people (n := (r+1)*m) (· / m) hr fun i l =>
    ⟨i*m,Nat.mul_lt_mul_of_pos_right l hm,Nat.mul_div_cancel _ hm⟩
  have b := two_people (n := (r+1)*m) (· % (r+1)) hr fun i l =>
    ⟨i,Nat.lt_of_lt_of_le l (Nat.le_mul_of_pos_right _ hm),Nat.mod_eq_of_lt l⟩
  exact ⟨cover_law a.1 a.2 d c pos,cover_law b.1 b.2 d c pos⟩

end Delegation.First
