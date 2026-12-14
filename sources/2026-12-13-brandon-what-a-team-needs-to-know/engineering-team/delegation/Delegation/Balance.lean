import Delegation.Reviews

/-!
Fixed rounds and a total number of ordered comparisons. An integer-valued
supporting inequality proves equalizing the batches is optimal, without
real analysis, logs, or a library inequality for means.
-/
namespace Delegation.Rounds

theorem up_bound (q d : Nat) :
    (q+d+1) * (q+1)^d ≤ (q+1) * (q+2)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step : (q+d+2)*(q+1) ≤ (q+d+1)*(q+2) := by
      rw [Nat.succ_mul (q+d+1),Nat.mul_succ (q+d+1) (q+1)]
      omega
    rw [Nat.pow_succ,Nat.pow_succ (q+2)]
    calc
      _ = (q+d+2)*(q+1) * (q+1)^d := by
        rw [show q+d.succ+1 = q+d+2 by omega]
        ac_rfl
      _ ≤ (q+d+1)*(q+2) * (q+1)^d := Nat.mul_le_mul_right _ step
      _ = ((q+d+1)*(q+1)^d)*(q+2) := by ac_rfl
      _ ≤ _ := by rw [← Nat.mul_assoc (q+1)]; exact Nat.mul_le_mul_right _ ih

theorem down_bound (q d x : Nat) (eq : x+d = q) :
    (x+1)*(q+2)^d ≤ (q+1)*(q+1)^d := by
  induction d generalizing x with
  | zero => simp at eq; simp [eq]
  | succ d ih =>
    have step : (x+1)*(q+2) ≤ (x+2)*(q+1) := by
      rw [Nat.succ_mul (x+1),Nat.mul_succ (x+1) (q+1)]
      omega
    rw [Nat.pow_succ,Nat.pow_succ (q+1)]
    calc
      _ = (x+1)*(q+2)*(q+2)^d := by ac_rfl
      _ ≤ (x+2)*(q+1)*(q+2)^d := Nat.mul_le_mul_right _ step
      _ = ((x+2)*(q+2)^d)*(q+1) := by ac_rfl
      _ ≤ _ := by
        rw [← Nat.mul_assoc (q+1)]
        exact Nat.mul_le_mul_right _ (ih (x+1) (by omega))

theorem support (q x : Nat) :
    (x+1) * ((q+1)^x * (q+2)^q) ≤ (q+1) * ((q+1)^q * (q+2)^x) := by
  rcases Nat.le_total q x with lo | hi
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [Nat.pow_add, Nat.pow_add (q+2)]
    calc
      _ = ((q+d+1)*(q+1)^d) * ((q+1)^q * (q+2)^q) := by ac_rfl
      _ ≤ ((q+1)*(q+2)^d) * ((q+1)^q * (q+2)^q) := Nat.mul_le_mul_right _ (up_bound q d)
      _ = _ := by ac_rfl
  · let d := q - x
    have eq : q = x+d := by unfold d; omega
    have aux (a : Nat) : a^q = a^x * a^d := by rw [eq,Nat.pow_add]
    rw [aux (q+2),aux (q+1)]
    calc
      _ = ((x+1)*(q+2)^d) * ((q+1)^x * (q+2)^x) := by ac_rfl
      _ ≤ ((q+1)*(q+1)^d) * ((q+1)^x * (q+2)^x) :=
        Nat.mul_le_mul_right _ (down_bound q d x eq.symm)
      _ = _ := by ac_rfl

def scale (q n b : Nat) := (q+1)^b * (q+2)^(q*n)
def ceiling (q n b : Nat) := (q+1)^n * ((q+1)^(q*n) * (q+2)^b)

theorem scale_pos (q n b : Nat) : 0 < scale q n b :=
  Nat.mul_pos (Nat.pow_pos (Nat.zero_lt_succ _)) (Nat.pow_pos (Nat.zero_lt_succ _))

theorem scale_cons (q n b x : Nat) :
    scale q (n+1) (x+b) = ((q+1)^x * (q+2)^q) * scale q n b := by
  unfold scale
  rw [Nat.mul_succ,Nat.pow_add,Nat.pow_add (q+2)]
  ac_rfl

theorem ceiling_cons (q n b x : Nat) :
    ceiling q (n+1) (x+b) = ((q+1) * ((q+1)^q * (q+2)^x)) * ceiling q n b := by
  unfold ceiling
  rw [Nat.mul_succ,Nat.pow_succ,Nat.pow_add,Nat.pow_add (q+2)]
  ac_rfl

theorem product_bound (bs : List Nat) (q : Nat) :
    power bs * scale q bs.length bs.sum ≤ ceiling q bs.length bs.sum := by
  induction bs with
  | nil => simp [scale,ceiling,power]
  | cons x xs ih =>
    rw [power,List.length_cons,List.sum_cons,scale_cons,ceiling_cons]
    calc
      _ = ((x+1)*((q+1)^x*(q+2)^q)) * (power xs*scale q xs.length xs.sum) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (support q x) ih

theorem product_equal (bs : List Nat) (q : Nat)
    (balanced : ∀ x, x ∈ bs → x = q ∨ x = q+1) :
    power bs * scale q bs.length bs.sum = ceiling q bs.length bs.sum := by
  induction bs with
  | nil => simp [scale,ceiling,power]
  | cons x xs ih =>
    have sub := ih (fun u m => balanced u (List.mem_cons_of_mem _ m))
    have step : (x+1) * ((q+1)^x * (q+2)^q) = (q+1) * ((q+1)^q * (q+2)^x) := by
      rcases balanced x List.mem_cons_self with eq|eq
      · rw [eq]
      · rw [eq,Nat.pow_succ (q+1) q,Nat.pow_succ (q+2) q]
        ac_rfl
    rw [power,List.length_cons,List.sum_cons,scale_cons,ceiling_cons,← sub,← step]
    ac_rfl

theorem extend_budget {bs : List Nat} (nonempty : bs ≠ []) (B : Nat) (enough : bs.sum ≤ B) :
    ∃ ys : List Nat, ys.length = bs.length ∧ ys.sum = B ∧ power bs ≤ power ys := by
  cases bs with
  | nil => contradiction
  | cons x xs =>
    rw [List.sum_cons] at enough
    refine ⟨(B-xs.sum)::xs,rfl,by rw [List.sum_cons]; omega,?_⟩
    exact Nat.mul_le_mul_right (power xs) (by omega : x+1 ≤ B-xs.sum+1)

theorem balance_bound {best bs : List Nat} {q : Nat}
    (balanced : ∀ x, x ∈ best → x = q ∨ x = q+1)
    (len : bs.length = best.length) (budget : bs.sum ≤ best.sum) :
    power bs ≤ power best := by
  by_cases empty : bs = []
  · have hb : best = [] := List.length_eq_zero_iff.mp (by rw [← len,empty]; rfl)
    simp [empty,hb]
  obtain ⟨ys,n,total,more⟩ := extend_budget empty _ budget
  have ub := product_bound ys q
  rw [n,len,total,← product_equal best q balanced] at ub
  exact Nat.le_trans more (Nat.le_of_mul_le_mul_right ub (scale_pos _ _ _))

def balanced (rounds budget : Nat) : List Nat :=
  List.replicate (budget % rounds) (budget / rounds + 1) ++
  List.replicate (rounds - budget % rounds) (budget / rounds)

theorem choices (r b : Nat) :
    ∀ x, x ∈ balanced r b → x = b/r ∨ x = b/r+1 := by
  intro x h
  simp only [balanced,List.mem_append,List.mem_replicate] at h
  exact h.elim (fun high => .inr high.2) (fun low => .inl low.2)

theorem balanced_length {r : Nat} (b : Nat) (pos : 0 < r) :
    (balanced r b).length = r := by
  have := Nat.mod_lt b pos
  simp [balanced]
  omega

theorem sum_append (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem balanced_sum {r : Nat} (b : Nat) (pos : 0 < r) :
    (balanced r b).sum = b := by
  have lt := Nat.mod_lt b pos
  simp only [balanced,sum_append,List.sum_replicate_nat,Nat.mul_succ]
  have eq : (b%r)* (b/r) + (r-b%r)*(b/r) = r*(b/r) := by
    rw [← Nat.add_mul,show b%r+(r-b%r) = r by omega]
  have := Nat.div_add_mod b r
  omega

theorem balanced_optimal {r : Nat} (pos : 0 < r) {b : Nat} {xs : List Nat}
    (len : xs.length = r) (budget : xs.sum ≤ b) :
    power xs ≤ power (balanced r b) :=
  balance_bound (choices r b) (by rw [len,balanced_length b pos]) (by rwa [balanced_sum b pos])

end Delegation.Rounds
