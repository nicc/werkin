import Delegation.Monitor

/-!
Can throughput be rescued by mixing review sizes? In this model a
nonempty batch of j comparisons exposes the process to a disturbance
in [0,g j]. There is no upper bound on j, and the next j may depend on
the entire history. The guarantee includes now and every future step.
-/
namespace Delegation.Rounds.Live

variable {S : Type}

def Adaptive (m : Monitor S) (t : Nat) (g : Nat → Nat) : Nat → S → Nat → Prop
  | 0, s, x => x ≤ m.estimate s + t ∧ m.estimate s ≤ x+t
  | r+1, s, x =>
    x ≤ m.estimate s + t ∧ m.estimate s ≤ x+t ∧ 0 < (m.read s).length ∧
      ∀ y, x ≤ y → y ≤ x+g (m.read s).length →
        Adaptive m t g r (m.update s (raw x (m.read s))) y

def CanTrack (t : Nat) (g : Nat → Nat) (low n : Nat) : Prop :=
  ∃ (S : Type) (m : Monitor S) (s : S),
    ∀ x, low ≤ x → x < low+n → ∀ r, Adaptive m t g r s x

/-- One bad rate reduces any positive residual capacity by at least
one more position, as long as the residual is bounded by W. -/
theorem shrink {w k d c : Nat} (bound : c ≤ w) (bad : k*w < (k+1)*d) :
    (k+1)*(c-d) ≤ c-1 := by
  rw [Nat.mul_sub,Nat.succ_mul k c]
  have := Nat.mul_le_mul_left k bound
  omega

theorem loses_one {t : Nat} {g : Nat → Nat}
    (slow : ∀ k, 0 < k → k*(2*t+1) < (k+1)*g k)
    (m : Monitor S) (r : Nat) (s : S) (low n : Nat)
    (works : ∀ x, low ≤ x → x < low+n → Adaptive m t g r s x) :
    n ≤ 2*t+1-r := by
  induction r generalizing s low n with
  | zero =>
    by_cases zero : n = 0
    · omega
    have l := works low (Nat.le_refl _) (by omega)
    have u := works (low+n-1) (by omega) (by omega)
    rw [Adaptive] at l u
    omega
  | succ r ih =>
    by_cases zero : n = 0
    · omega
    let qs := m.read s
    let j := qs.length
    let w := 2*t+1-r-g j
    have initial := works low (Nat.le_refl _) (by omega)
    have decrease : (j+1)*w ≤ 2*t+1-(r+1) := by
      rw [← Nat.sub_sub]
      exact shrink (Nat.sub_le _ _) (slow j initial.2.2.1)
    apply Nat.le_trans _ decrease
    apply Nat.le_of_not_lt
    intro small
    obtain ⟨z,l,h,eq⟩ := plateau qs low w
    change (qs.length+1)*w < n at small
    have fail : w + g j + 1 ≤ 2*t+1-r := by
      apply ih (m.update s (raw z qs)) z
      intro y lo hi
      let x := min y (z+w)
      have xl : z ≤ x := by unfold x; omega
      have xu : x ≤ z+w := by unfold x; omega
      have step := works x (by omega) (by omega)
      have same : raw x (m.read s) = raw z qs := eq x xl xu
      rw [Adaptive,same] at step
      exact step.2.2.2 y (by unfold x; omega)
        (show y ≤ x+g j by unfold x; omega)
    unfold w at fail
    omega

theorem run_fixed (t a : Nat) (g : Nat → Nat) (pos : 0 < a) (r x low : Nat)
    (h : Safe (follow t a (g a)) t a (g a) r low x) :
    Adaptive (follow t a (g a)) t g r low x := by
  induction r generalizing x low with
  | zero => exact h
  | succ r ih =>
    rw [Adaptive]
    have size : ((follow t a (g a)).read low).length = a := grid_size _ _ _
    rw [size]
    exact ⟨h.1,h.2.1,pos,fun y ly hy => ih y _ (h.2.2.2 y ly hy)⟩

/-- Unlimited history-dependent scheduling succeeds iff one stationary
batch size succeeds. This is specific to adversarial intervals and a
time-homogeneous disturbance function. -/
theorem no_mixture {n : Nat} (live : 0 < n) (t : Nat) (g : Nat → Nat) (low : Nat) :
    CanTrack t g low n ↔ n ≤ 2*t+1 ∧ ∃ k, 0 < k ∧ (k+1)*g k ≤ k*(2*t+1) := by
  constructor
  · rintro ⟨S,m,s,h⟩
    have l := h low (Nat.le_refl _) (by omega) 0
    have u := h (low+n-1) (by omega) (by omega) 0
    rw [Adaptive] at l u
    refine ⟨by omega,?_⟩
    apply Classical.byContradiction
    intro bad
    have slow : ∀ k, 0 < k → k*(2*t+1) < (k+1)*g k := by
      intro k pos
      exact Nat.lt_of_not_ge (fun ok => bad ⟨k,pos,ok⟩)
    have := loses_one slow m (2*t+1) s low n (fun x lo hi => h x lo hi _)
    omega
  · rintro ⟨width,k,pos,rate⟩
    refine ⟨Nat,follow t k (g k),low,?_⟩
    intro x lo hi r
    exact run_fixed _ _ _ pos _ _ _ (maintain rate r low x lo (by omega))

end Delegation.Rounds.Live
