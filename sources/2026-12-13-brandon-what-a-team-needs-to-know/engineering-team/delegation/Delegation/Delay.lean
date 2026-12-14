import Delegation.Tracking

/-!
How delay is amplified through a sequence of observations. Each slot
specifies (comparison allowance, width of possible increments).
-/
namespace Delegation.Rounds.Live

def fixed (t : Nat) : List (Nat × Nat) → Calendar
  | [] => .deploy t
  | (a,d)::xs => .step a (fun _ => d) (fun _ => fixed t xs)

theorem fixed_cons (t a d : Nat) (xs : List (Nat × Nat)) :
    cap (fixed t ((a,d)::xs)) = (a+1)*(cap (fixed t xs) - d) := by
  let f := fun i => (i+1)*(cap (fixed t xs) - d)
  have sel := greatest_spec f a
  apply Nat.le_antisymm
  · change (greatest f a).1 ≤ f a
    rw [sel.2.1]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ sel.1)
  · exact sel.2.2 a (Nat.le_refl _)

def loss : List (Nat × Nat) → Nat
  | [] => 0
  | (a,d)::xs => (a+1)*(d + loss xs)

/-- The cost of drift after a slot equals its width times the product
of the fanouts through that slot, up to saturation at zero capacity. -/
theorem delay_identity (t : Nat) (xs : List (Nat × Nat)) :
    cap (fixed t xs) = power (xs.map Prod.fst) * (2*t+1) - loss xs := by
  induction xs with
  | nil => simp [fixed,cap,power,loss]
  | cons x xs ih =>
    obtain ⟨a,d⟩ := x
    rw [fixed_cons,ih,List.map_cons,power,loss,Nat.sub_sub,Nat.add_comm (loss _),
      Nat.mul_sub,Nat.mul_assoc]

/-- A delay moved toward the end (across b cuts) costs an additional
(a+1)*b*d units of capacity before saturation. -/
theorem move_later (t a b d e f : Nat) (xs : List (Nat × Nat)) :
    cap (fixed t ((a,e)::(b,f+d)::xs)) =
      cap (fixed t ((a,e+d)::(b,f)::xs)) - (a+1)*b*d := by
  rw [delay_identity,delay_identity,List.map_cons,List.map_cons,List.map_cons,List.map_cons]
  rw [Nat.sub_sub]
  have eq : loss ((a,e)::(b,f+d)::xs) = loss ((a,e+d)::(b,f)::xs) + (a+1)*b*d := by
    rw [loss,loss,loss,loss]
    simp only [Nat.mul_add,Nat.succ_mul b d,Nat.mul_assoc]
    omega
  rw [eq]

/-- When two slots have equal delays, putting the larger batch last
can only help. This holds independent of all later slots. -/
theorem later_batch (t a b d : Nat) (xs : List (Nat × Nat)) (le : a ≤ b) :
    cap (fixed t ((b,d)::(a,d)::xs)) ≤ cap (fixed t ((a,d)::(b,d)::xs)) := by
  rw [delay_identity,delay_identity]
  simp only [List.map_cons,power,loss,Nat.mul_add]
  rw [Nat.mul_left_comm (b+1) (a+1),Nat.mul_left_comm (b+1) (a+1),Nat.mul_left_comm (b+1) (a+1)]
  apply Nat.sub_le_sub_left
  have : (a+1)*d ≤ (b+1)*d := Nat.mul_le_mul_right d (Nat.succ_le_succ le)
  omega

/-- For a single deterioration budget and constant observation rates,
sampling fresh data never has less capacity than remaining on the
original snapshot until all the delay has accumulated. -/
theorem loss_bound (xs : List (Nat × Nat)) :
    loss xs ≤ power (xs.map Prod.fst) * (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [loss]
  | cons p xs ih =>
    obtain ⟨a,d⟩ := p
    simp only [loss,List.map_cons,power,List.sum_cons,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left d (positive _)) ih

theorem fresh_advantage (t : Nat) (xs : List (Nat × Nat)) :
    power (xs.map Prod.fst) * ((2*t+1) - (xs.map Prod.snd).sum) ≤ cap (fixed t xs) := by
  rw [delay_identity,Nat.mul_sub]
  exact Nat.sub_le_sub_left (loss_bound xs) _

/-- Shared total budget. Calendar specifies the remaining amount.
A subsequent round may use a different number of cuts on each branch. -/
def pooled (t : Nat) : List Nat → Nat → Calendar
  | [], _ => .deploy t
  | d::ds, b => .step b (fun _ => d) (fun j => pooled t ds (b-j))

def chosen (t : Nat) : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | d::ds, b =>
    let j := (greatest (fun i => (i+1)*(cap (pooled t ds (b-i)) - d)) b).2
    (j,d)::chosen t ds (b-j)

theorem chosen_spec (t : Nat) (ds : List Nat) (b : Nat) :
    (chosen t ds b).map Prod.snd = ds ∧
    ((chosen t ds b).map Prod.fst).sum ≤ b ∧
    cap (fixed t (chosen t ds b)) = cap (pooled t ds b) := by
  induction ds generalizing b with
  | nil => exact ⟨rfl,Nat.zero_le _,rfl⟩
  | cons d ds ih =>
    let f := fun i => (i+1)*(cap (pooled t ds (b-i)) - d)
    let j := (greatest f b).2
    have sel := greatest_spec f b
    have within : j ≤ b := sel.1
    obtain ⟨same,budget,eq⟩ := ih (b-j)
    change ((j,d)::chosen t ds (b-j)).map Prod.snd = d::ds ∧
        (((j,d)::chosen t ds (b-j)).map Prod.fst).sum ≤ b ∧
        cap (fixed t ((j,d)::chosen t ds (b-j))) = (greatest f b).1
    refine ⟨by simp [same],by simp only [List.map_cons,List.sum_cons]; omega,?_⟩
    rw [fixed_cons,eq]
    exact sel.2.1.symm

theorem no_scheduling_gain (t : Nat) (ds : List Nat) (b low n : Nat) :
    (∃ p, Works (pooled t ds b) p low n) ↔
      ∃ p, Works (fixed t (chosen t ds b)) p low n := by
  rw [frontier,frontier,(chosen_spec t ds b).2.2]

end Delegation.Rounds.Live
