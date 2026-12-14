import Delegation.Retool

/-! The largest number of target residuals in one source class is the
largest capacity of the target on any undivided source interval. -/
namespace Delegation.Retool
open Thresholds

def Bare (K : Keys) (p r : Nat) := ∀ i, p < i → i ≤ p+r → K i = false
def offset (L : Keys) (p : Nat) : Keys := fun i => L (i+p)

variable {n p r : Nat} {K L : Keys}

theorem move (L : Keys) (p : Nat) : offset (lower L) p = offset L (p+1) := by
  funext i
  simp [offset,lower,Nat.add_assoc]

theorem at_zero (L : Keys) : offset L 0 = L := rfl

theorem child_bound (n : Nat) (L : Keys) :
    capacity n L ≤ capacity (n+1) L ∧ capacity n (lower L) ≤ capacity (n+1) L := by
  cases e : active (n+1) L
  · obtain ⟨a,b⟩ := children e
    simp [dormant a,dormant b,dormant e]
  · rw [capacity,if_pos e]
    omega

theorem step_bound (n : Nat) (K L : Keys) :
    width n K L ≤ width (n+1) K L ∧
    width n (lower K) (lower L) ≤ width (n+1) K L := by
  simp only [width]
  split
  · exact ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩
  · rename_i no
    obtain ⟨a,b⟩ := children (Bool.eq_false_iff.mpr no)
    have aux {j : Nat} {J : Keys} (off : active j J = false) (H : Keys) :
        width j J H = capacity j H := by
      cases j with
      | zero => rfl
      | succ j => rw [width,if_neg (Bool.eq_false_iff.mp off)]
    rw [aux a,aux b]
    exact child_bound _ _

theorem cold (off : active n K = false) (L : Keys) : width n K L = capacity n L := by
  cases n with
  | zero => rfl
  | succ n => rw [width,if_neg (Bool.eq_false_iff.mp off)]

theorem from_gap (L : Keys) (fits : p+r ≤ n) (bare : Bare K p r) :
    capacity r (offset L p) ≤ width n K L := by
  induction n generalizing p K L with
  | zero =>
    have : r = 0 := by omega
    rw [this]
    exact Nat.le_refl 1
  | succ n ih =>
    by_cases full : r = n+1
    · have z : p = 0 := by omega
      subst p
      subst r
      have off : active (n+1) K = false := by
        apply Bool.eq_false_iff.mpr
        rintro h
        obtain ⟨i,a,b,c⟩ := active_iff.mp h
        simp [bare i a (by omega)] at c
      rw [at_zero,cold off]
      exact Nat.le_refl _
    cases p with
    | zero => exact Nat.le_trans (ih L (by omega) bare) (step_bound _ _ _).1
    | succ p =>
      rw [← move]
      exact Nat.le_trans (ih (lower L) (by omega) (fun i a b => bare (i+1) (by omega) (by omega)))
        (step_bound _ _ _).2

theorem witness_gap (n : Nat) (K L : Keys) :
    ∃ p r, p+r ≤ n ∧ Bare K p r ∧ width n K L = capacity r (offset L p) := by
  induction n generalizing K L with
  | zero => exact ⟨0,0,Nat.le_refl _,fun _ l h => by omega,rfl⟩
  | succ n ih =>
    rw [width]
    split
    · by_cases le : width n (lower K) (lower L) ≤ width n K L
      · obtain ⟨p,r,fits,bare,eq⟩ := ih K L
        exact ⟨p,r,by omega,bare,(Nat.max_eq_left le).trans eq⟩
      · obtain ⟨p,r,fits,bare,eq⟩ := ih (lower K) (lower L)
        rw [move] at eq
        refine ⟨p+1,r,by omega,?_,(Nat.max_eq_right (Nat.le_of_not_ge le)).trans eq⟩
        rintro (_|i) a b
        · omega
        · exact bare i (by omega) (by omega)
    · rename_i no
      exact ⟨0,n+1,by omega,fun i lo hi => Bool.eq_false_iff.mpr (fun h =>
        no (active_iff.mpr ⟨i,lo,by omega,h⟩)),rfl⟩

theorem largest_capacity {c : Nat} :
    width n K L ≤ c ↔ ∀ p r, p+r ≤ n → Bare K p r → capacity r (offset L p) ≤ c := by
  constructor
  · exact fun h _ _ fits bare => Nat.le_trans (from_gap _ fits bare) h
  · intro h
    obtain ⟨p,r,fits,bare,eq⟩ := witness_gap n K L
    rw [eq]
    exact h _ _ fits bare

theorem hardest {b : Nat} :
    Upgrade n K L b ↔ ∀ p r, p+r ≤ n → Bare K p r → capacity r (offset L p) ≤ 2^b := by
  rw [exact_price,digits_iff,largest_capacity]

end Delegation.Retool
