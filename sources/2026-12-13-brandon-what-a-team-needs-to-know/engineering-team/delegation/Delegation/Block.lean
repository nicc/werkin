import Delegation.Bottleneck
import Delegation.Choice

/-!
A finite optimizer for arbitrary response caps. A closed-form theorem
for powers of two gives a block width independent of the database size.
-/
namespace Delegation.Index
open Distributed

def Cost (h a b c : Nat) := h*b+a*c

def tariff (n : Nat) (p : Exchange n) (h a : Nat) (x : Case n) :=
  Cost h a (volume (work n) x false p) (volume (work n) x true p)

def Budget (n h a z : Nat) :=
  ∃ p, Accurate n p ∧ ∀ x, tariff n p h a x ≤ z

theorem budget_iff {n : Nat} (pos : 0 < n) (h a z : Nat) :
    Budget n h a z ↔ ∃ b c, Cost h a b c ≤ z ∧ n ≤ 2^b*c :=
  any_tariff pos (fun b c => Cost h a b c ≤ z)

def allowed (n limit : Nat) (f : Nat → Nat) :=
  ∃ p, Accurate n p ∧ ∀ x, let b := volume (work n) x false p
                           b ≤ limit ∧ volume (work n) x true p ≤ f b

def config (limit : Nat) (f : Nat → Nat) :=
  let j := (greatest (fun i => 2^i*f i) limit).2
  (j,f j)

theorem fit_iff {n : Nat} (pos : 0 < n) (limit : Nat) (f : Nat → Nat) :
    allowed n limit f ↔ n ≤ 2^(config limit f).1 * (config limit f).2 := by
  have sel := greatest_spec (fun i => 2^i*f i) limit
  unfold allowed
  rw [any_tariff pos (fun b c => b ≤ limit ∧ c ≤ f b)]
  constructor
  · rintro ⟨b,c,⟨lb,lc⟩,ok⟩
    have bound := sel.2.2 b lb
    rw [sel.2.1] at bound
    exact Nat.le_trans ok (Nat.le_trans (Nat.mul_le_mul_left _ lc) bound)
  · intro room
    exact ⟨_,_,⟨sel.1,Nat.le_refl _⟩,room⟩

theorem two_linear (d : Nat) : d+1 ≤ 2^d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [Nat.pow_succ]; omega

/-- Two local comparisons suffice against all longer interactive plans. -/
theorem compare_blocks {h a b k j u : Nat}
    (upper : k = 0 ∨ a*2^k ≤ 2*h) (lower : b = 0 ∨ h ≤ a*2^k)
    (room : 2^b * 2^k ≤ 2^j * u) : Cost h a b (2^k) ≤ Cost h a j u := by
  unfold Cost
  rcases Nat.le_total b j with more|less
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le more
    rw [Nat.pow_add,Nat.mul_assoc] at room
    have small := Nat.le_of_mul_le_mul_left room (Nat.two_pow_pos _)
    rw [Nat.mul_add h]
    cases d with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at small
      have := Nat.mul_le_mul_left a small
      omega
    | succ d =>
      rcases upper with rfl|ua
      · have positive : 0 < u := by
          by_cases u0 : u = 0
          · simp [u0] at small
          · omega
        rw [Nat.pow_zero]
        have : a*1 ≤ a*u := Nat.mul_le_mul_left _ positive
        omega
      · cases d with
        | zero =>
          have le := Nat.mul_le_mul_left a small
          rw [Nat.pow_one,Nat.mul_left_comm] at le
          rw [Nat.mul_one]
          omega
        | succ d =>
          have enough : 2*h ≤ h*(d+1+1) := by
            rw [Nat.mul_comm 2]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le less
    rw [Nat.pow_add,Nat.mul_assoc] at room
    have large := Nat.le_of_mul_le_mul_left room (Nat.two_pow_pos _)
    have chunk := Nat.le_trans (Nat.mul_le_mul_right (2^k) (two_linear d)) large
    have budget := Nat.mul_le_mul_left a chunk
    rw [Nat.succ_mul d,Nat.mul_add,Nat.mul_left_comm a d] at budget
    rw [Nat.mul_add h,Nat.mul_comm h d]
    rcases lower with zero|lh
    · have dz : d = 0 := by omega
      rw [dz,Nat.zero_mul] at *
      omega
    · have := Nat.mul_le_mul_left d lh
      omega

def Optimal (n h a z : Nat) : Prop := Budget n h a z ∧ ∀ v, Budget n h a v → z ≤ v

/-- Compare the price of another bit from the person with the price of
halving or doubling the report. Both boundaries are included. -/
theorem block_iff (b k h a : Nat) :
    Optimal (2^b*2^k) h a (Cost h a b (2^k)) ↔
      (k = 0 ∨ a*2^k ≤ 2*h) ∧ (b = 0 ∨ h ≤ a*2^k) := by
  have pos := Nat.mul_pos (Nat.two_pow_pos b) (Nat.two_pow_pos k)
  constructor
  · rintro ⟨_,best⟩
    have bound (j u : Nat) (hroom : 2^b * 2^k ≤ 2^j * u) :
        Cost h a b (2^k) ≤ Cost h a j u :=
      best _ ((budget_iff pos h a _).mpr ⟨j,u,Nat.le_refl _,hroom⟩)
    constructor
    · cases k with
      | zero => exact Or.inl rfl
      | succ k =>
        right
        have le := bound (b+1) (2^k) (by rw [Nat.pow_succ,Nat.pow_succ]; exact Nat.le_of_eq (by ac_rfl))
        unfold Cost at le
        rw [Nat.mul_succ h,Nat.pow_succ,← Nat.mul_assoc a] at le
        rw [Nat.pow_succ,← Nat.mul_assoc a]
        omega
    · cases b with
      | zero => exact Or.inl rfl
      | succ b =>
        right
        have le := bound b (2 * 2^k) (by rw [Nat.pow_succ,Nat.mul_assoc]; exact Nat.le_refl _)
        unfold Cost at le
        rw [Nat.mul_succ h,Nat.mul_left_comm a 2] at le
        omega
  · rintro ⟨up,down⟩
    refine ⟨(budget_iff pos h a _).mpr ⟨b,2^k,Nat.le_refl _,Nat.le_refl _⟩,?_⟩
    intro v feasible
    obtain ⟨j,u,le,room⟩ := (budget_iff pos h a _).mp feasible
    exact Nat.le_trans (compare_blocks up down room) le

/-- A sixteen-bit response block is optimal across *all* these task
sizes, for one unit to send a fact and twelve to direct attention. -/
theorem fixed_width (b : Nat) :
    Optimal (2^b*16) 12 1 (12*b+16) := by
  change Optimal (2^b * 2^4) 12 1 (Cost 12 1 b (2^4))
  rw [block_iff]
  exact ⟨Or.inr (by decide),Or.inr (by decide)⟩

end Delegation.Index
