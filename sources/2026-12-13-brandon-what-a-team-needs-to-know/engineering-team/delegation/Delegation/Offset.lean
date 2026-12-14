import Delegation.Beacon

/-!
Exact price of phase misalignment. A marker at cleanup needs only one
worker state. The very same one-bit instrument moved earlier can force
an arbitrarily large finite-state worker.
-/
namespace Delegation.Beacon
variable {p q m : Nat}

def pos (p q i : Nat) :=
  if i < q then i else if p < q then i-q else q

theorem positive (p q : Nat) : 0 < need p q := by unfold need; split <;> omega

def reset (fits : need p q ≤ m) : Fin m := ⟨0,Nat.lt_of_lt_of_le (positive p q) fits⟩

def tick (p q i : Nat) :=
  if i+1 < q then i+1 else if p < q then 0 else q

theorem tick_lt (fits : need p q ≤ m) (i : Nat) : tick p q i < m := by
  unfold need at fits
  unfold tick
  split <;> (try split) <;> split at fits <;> omega

def worker (fits : need p q ≤ m) : Reader (Fin m) where
  emit s pulse := if pulse then decide (q = 0) else decide (s.val+1 = q)
  move s pulse := if pulse then reset fits else ⟨tick p q s.val,tick_lt fits s.val⟩

theorem track (fits : need p q ≤ m) (i : Nat) (inside : i < p+q) :
    (silent (worker fits) (reset fits) i).val = pos p q i := by
  induction i with
  | zero =>
    change 0 = pos p q 0
    unfold pos
    split <;> (try split) <;> omega
  | succ i ih =>
    change tick p q (silent (worker fits) (reset fits) i).val = pos p q (i+1)
    rw [ih (by omega)]
    unfold tick pos
    split <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem works (fits : need p q ≤ m) (s : Fin m) : Correct p q (worker fits) s := by
  intro r
  refine ⟨rfl,?_⟩
  intro i inside
  change decide ((silent (worker fits) (reset fits) i).val + 1 = q) = _
  rw [track fits i inside]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,pos]
  split <;> (try split) <;> omega

theorem exact (p q m : Nat) :
    (∃ a : Reader (Fin m), ∃ s, Correct p q a s) ↔ need p q ≤ m := by
  constructor
  · rintro ⟨_,_,ok⟩
    exact lower ok
  · exact fun fits => ⟨worker fits,reset fits,works fits _⟩

theorem aligned (n : Nat) : need n 0 = 1 := by simp [need]
theorem earliest {n : Nat} (pos : 0 < n) : need 0 n = n := by simp [need,pos]
theorem examples : need 64 0 = 1 ∧ need 63 1 = 2 ∧ need 32 32 = 33 ∧ need 0 64 = 64 := by decide

end Delegation.Beacon
