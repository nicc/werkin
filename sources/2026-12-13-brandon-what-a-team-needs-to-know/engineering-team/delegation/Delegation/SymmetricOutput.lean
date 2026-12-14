import Delegation.SharedMemory

/-!
Any observation of a window depending only on its number of true flags.
It may return arbitrary labels, including repeatedly returning to the same
label. Only the adjacent changes will matter for the memory problem.
-/
namespace Delegation.Symmetric
open Rolling Memory Thresholds

variable {A : Type} {n : Nat} {f : Nat → A} {K : Keys} {x y : Bits n}

/-- K may take either value at zero. Only positive boundaries are used. -/
def Changes (f : Nat → A) (K : Keys) := ∀ j, K (j+1) = true ↔ f j ≠ f (j+1)

def lift (f : Nat → A) := fun j => f (j+1)

def cuts [DecidableEq A] (f : Nat → A) : Keys := fun k => decide (f (k-1) ≠ f k)

theorem exact_cuts [DecidableEq A] (f : Nat → A) : Changes f (cuts f) := by
  intro j; simp [cuts]

theorem raised (e : Changes f K) : Changes (lift f) (lower K) :=
  fun j => e (j+1)

theorem flat (e : Changes f K) (off : active n K ≠ true) {a b : Nat} (l : a ≤ n) (h : b ≤ n) :
    f a = f b := by
  have one (m : Nat) (le : m ≤ n) : f m = f 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have forward : f m = f (m+1) := Classical.byContradiction fun ne =>
        off (active_iff.mpr ⟨m+1,by omega,le,(e m).mpr ne⟩)
      exact forward.symm.trans (ih (by omega))
  exact (one _ l).trans (one _ h).symm

def meter (n : Nat) (f : Nat → A) : Machine (Bits n) Bool A :=
  ⟨shift n,fun z => f (Bits.weight n z)⟩

def Behavior (n : Nat) (f : Nat → A) (x y : Bits n) :=
  ∀ t, t ≤ n → ∀ u, u ≤ t → f (retained n x t + u) = f (retained n y t + u)

theorem future (h : Behavior n f x y) (b : Bool) :
    Behavior n f (shift n x b) (shift n y b) := by
  intro t ht u hu
  by_cases big : n ≤ t
  · rw [expired _ big,expired _ big]
  rw [arrives _ b (by omega),arrives _ b (by omega),Nat.add_assoc,Nat.add_assoc]
  exact h (t+1) (by omega) _ (by unfold digit; split <;> omega)

theorem history : Equivalent (meter n f) x y ↔ Behavior n f x y := by
  constructor
  · intro eq t
    induction t generalizing x y with
    | zero =>
      intro _ u le
      simpa [show u = 0 by omega,now,meter] using today _ eq
    | succ t ih =>
      intro l u h
      cases u with
      | zero =>
        have a := ih (tomorrow _ eq false) (by omega) 0 (by omega)
        simpa [meter,arrives x false l,arrives y false l,digit] using a
      | succ u =>
        have a := ih (tomorrow _ eq true) (by omega) u (by omega)
        simpa [meter,arrives x true l,arrives y true l,digit,Nat.add_assoc,Nat.add_comm 1] using a
  · intro h
    funext es
    induction es generalizing x y with
    | nil => simpa [now] using h 0 (Nat.zero_le _) 0 (Nat.le_refl _)
    | cons b es ih => exact ih (future h b)

theorem observe_head (e : Changes f K) (on : active (n+1) K = true)
    {a b : Bool} {x y : Bits n} (h : Behavior (n+1) f (a,x) (b,y)) : a = b := by
  obtain ⟨j,l,r,c⟩ := active_iff.mp on
  cases j with
  | zero => omega
  | succ j =>
    have ne := (e j).mp c
    have diff := h n (by omega) j (by omega)
    cases a <;> cases b <;> simp [retained,expired _ (Nat.le_refl _),digit,Nat.add_comm 1] at diff ⊢
    · exact ne diff
    · exact ne diff.symm

theorem delegates {b : Bool} {x y : Bits n} :
    Behavior (n+1) f (b,x) (b,y) ↔ Behavior n (if b then lift f else f) x y := by
  constructor
  · intro h t l u a
    have e := h t (by omega) u a
    cases b <;> simpa [retained,l,digit,lift,Nat.add_assoc,Nat.add_comm 1] using e
  · intro h t l u a
    by_cases small : t ≤ n
    · have e := h t small u a
      cases b <;> simpa [retained,small,digit,lift,Nat.add_assoc,Nat.add_comm 1] using e
    · simp [retained,small]

end Delegation.Symmetric
