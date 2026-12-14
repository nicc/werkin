import Delegation.TrackingRate

/-!
Stationary feedback controller for a running guarantee at every step.
Arbitrary private memory is allowed. The construction needs one integer.
-/
namespace Delegation.Rounds.Live

structure Monitor (S : Type) where
  read : S → List Nat
  update : S → List Bool → S
  estimate : S → Nat

variable {S : Type}

def Safe (m : Monitor S) (t a d : Nat) : Nat → S → Nat → Prop
  | 0, s, x => x ≤ m.estimate s + t ∧ m.estimate s ≤ x+t
  | r+1, s, x =>
    x ≤ m.estimate s + t ∧ m.estimate s ≤ x+t ∧ (m.read s).length ≤ a ∧
      ∀ y, x ≤ y → y ≤ x+d → Safe m t a d r (m.update s (raw x (m.read s))) y

def unroll (m : Monitor S) : Nat → S → Dialogue
  | 0, s => .done (m.estimate s)
  | r+1, s => .review (m.read s) (fun bits => unroll m r (m.update s bits))

theorem unroll_good (m : Monitor S) (t a d r : Nat) (s : S) (x : Nat)
    (h : Safe m t a d r s x) : Good (clock t a d r) (unroll m r s) x := by
  induction r generalizing s x with
  | zero => exact h
  | succ r ih =>
    rw [Safe] at h
    unfold clock
    rw [List.replicate_succ,fixed,unroll,Good]
    exact ⟨h.2.2.1,fun y lo hi => ih _ _ (h.2.2.2 y lo hi)⟩

/-- As all runs remain in [low,low+2t], the stored lower endpoint
is enough to construct both a display and the next experiment. -/
def follow (t a d : Nat) : Monitor Nat where
  read low := grid low (2*t+1-d) a
  update low bits := low + bits.count true*(2*t+1-d)
  estimate low := low+t

theorem maintain {t a d : Nat} (rate : (a+1)*d ≤ a*(2*t+1)) (r low x : Nat)
    (lo : low ≤ x) (hi : x ≤ low+2*t) :
    Safe (follow t a d) t a d r low x := by
  induction r generalizing low x with
  | zero => simp only [Safe,follow]; omega
  | succ r ih =>
    simp only [Safe,follow,grid_size,count_eq_rank]
    refine ⟨by omega,by omega,Nat.le_refl _,?_⟩
    intro y ly hy
    have size : 2*t+1 ≤ (a+1)*(2*t+1-d) := by
      rw [Nat.mul_sub,Nat.succ_mul a (2*t+1)]
      omega
    have enough : d ≤ 2*t+1 := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ a)
      change (a+1)*d ≤ (a+1)*(2*t+1)
      rw [Nat.succ_mul a (2*t+1)]
      omega
    have cell := grid_cell (b := a) (width := 2*t+1-d) lo (by omega)
    dsimp only at cell
    apply ih <;> omega

def Forever (t a d low n : Nat) : Prop :=
  ∃ (S : Type) (m : Monitor S) (s : S),
    ∀ x, low ≤ x → x < low+n → ∀ r, Safe m t a d r s x

/-- Exact criterion for tracking at *every* observation including now.
The converse allows any controller state space and any update function. -/
theorem all_time {a n : Nat} (pos : 0 < a) (live : 0 < n) (t d low : Nat) :
    Forever t a d low n ↔ n ≤ 2*t+1 ∧ (a+1)*d ≤ a*(2*t+1) := by
  constructor
  · rintro ⟨S,m,s,h⟩
    have l := h low (Nat.le_refl _) (by omega) 0
    have u := h (low+n-1) (by omega) (by omega) 0
    rw [Safe] at l u
    refine ⟨by omega,?_⟩
    apply Nat.le_of_not_lt
    intro slow
    obtain ⟨r,impossible⟩ := no_horizon pos slow low
    apply impossible
    exact ⟨unroll m r s,fun x lo hi => unroll_good _ _ _ _ _ _ _ (h x lo (by omega) r)⟩
  · rintro ⟨width,rate⟩
    exact ⟨Nat,follow t a d,low,fun x lo hi r => maintain rate r low x lo (by omega)⟩

theorem one_bit (s t x : Nat) :
    Forever t 1 (2*s) x 1 ↔ 2*s ≤ t := by
  rw [all_time (by decide) (by decide)]
  omega

theorem fixed_example :
    (∀ x, Forever 2 1 2 x 5) ∧
      (∀ x, ¬ ∃ p, Works (clock 1 1 2 2) p x 1) := by
  constructor
  · intro x
    rw [all_time (by decide) (by decide)]
    decide
  · intro x
    rw [frontier]
    decide

end Delegation.Rounds.Live
