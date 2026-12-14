import Delegation.Delay

/-!
An exact tracking-rate transition. Any number of fresh reviews need
not be enough. If information arrives too slowly, even a known initial
state becomes impossible to track under arbitrary admissible disturbances.
-/
namespace Delegation.Rounds.Live

/-- Constant number of comparisons a. At each step there are d+1
possible increments. W = 2*t+1 positions fit one terminal action. -/
def clock (t a d r : Nat) := fixed t (List.replicate r (a,d))

theorem clock_step (t a d r : Nat) :
    cap (clock t a d (r+1)) = (a+1)*(cap (clock t a d r) - d) := by
  unfold clock
  rw [List.replicate_succ,fixed_cons]

/-- At and above the critical rate. -/
theorem expansion {t a d e : Nat} (h : a*(2*t+1) = (a+1)*d+e) (r : Nat) :
    a * cap (clock t a d r) = (a+1)*d + (a+1)^r*e := by
  induction r with
  | zero =>
    change a*(2*t+1) = _
    simpa using h
  | succ r ih =>
    rw [clock_step,Nat.mul_left_comm a (a+1),Nat.mul_sub,ih]
    have eq : (a+1)*d + (a+1)^r*e - a*d = d + (a+1)^r*e := by rw [Nat.succ_mul]; omega
    rw [eq,Nat.mul_add,Nat.pow_succ']
    rw [Nat.mul_assoc]

/-- At and below the critical rate. Subtraction saturates. -/
theorem contraction {t a d e : Nat} (h : a*(2*t+1)+e = (a+1)*d) (r : Nat) :
    a * cap (clock t a d r) = (a+1)*d - (a+1)^r*e := by
  induction r with
  | zero =>
    change a*(2*t+1) = _
    rw [Nat.pow_zero,Nat.one_mul]
    omega
  | succ r ih =>
    rw [clock_step,Nat.mul_left_comm a (a+1),Nat.mul_sub,ih]
    have eq : (a+1)*d - (a+1)^r*e - a*d = d - (a+1)^r*e := by rw [Nat.succ_mul]; omega
    rw [eq,Nat.mul_sub,Nat.pow_succ',Nat.mul_assoc]

theorem pow_lb {a : Nat} (pos : 0 < a) (r : Nat) : r+1 ≤ (a+1)^r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul ih (show 2 ≤ a+1 by omega)
    omega

theorem eventual_loss {t a d : Nat} (pos : 0 < a) (slow : a*(2*t+1) < (a+1)*d)
    (r : Nat) (late : (a+1)*d ≤ r) : cap (clock t a d r) = 0 := by
  let e := (a+1)*d - a*(2*t+1)
  have eq : a*(2*t+1)+e = (a+1)*d := by unfold e; omega
  have posE : 0 < e := by unfold e; omega
  have ub := Nat.le_trans (pow_lb pos r) (Nat.le_mul_of_pos_right _ posE)
  have loss := contraction eq r
  have zero : a * cap (clock t a d r) = 0 := by omega
  exact (Nat.mul_eq_zero.mp zero).resolve_left (Nat.ne_of_gt pos)

/-- With strict headroom the tracker can start from any finite interval
if it gets enough measurements before the decision. -/
theorem eventual_recovery {t a d : Nat} (pos : 0 < a) (fast : (a+1)*d < a*(2*t+1))
    (low n r : Nat) (enough : a*n ≤ r) : ∃ p, Works (clock t a d r) p low n := by
  rw [frontier]
  let e := a*(2*t+1)-(a+1)*d
  have eq : a*(2*t+1) = (a+1)*d+e := by unfold e; omega
  have posE : 0 < e := by unfold e; omega
  have ub := Nat.le_trans (pow_lb pos r) (Nat.le_mul_of_pos_right _ posE)
  have earn := expansion eq r
  apply Nat.le_of_mul_le_mul_left _ pos
  omega

/-- At the critical rate the initial uncertainty can be maintained
forever but it cannot be reduced at any horizon. -/
theorem critical {t a d : Nat} (pos : 0 < a) (exactly : a*(2*t+1) = (a+1)*d)
    (r : Nat) : cap (clock t a d r) = 2*t+1 := by
  have eq := expansion (e := 0) (t := t) (a := a) (d := d) (by omega) r
  rw [Nat.mul_zero,Nat.add_zero,← exactly] at eq
  exact Nat.eq_of_mul_eq_mul_left pos eq

theorem no_horizon {t a d : Nat} (pos : 0 < a) (slow : a*(2*t+1) < (a+1)*d)
    (x : Nat) : ∃ r, ¬ ∃ p, Works (clock t a d r) p x 1 := by
  refine ⟨(a+1)*d,?_⟩
  rw [frontier,eventual_loss pos slow _ (Nat.le_refl _)]
  omega

end Delegation.Rounds.Live
