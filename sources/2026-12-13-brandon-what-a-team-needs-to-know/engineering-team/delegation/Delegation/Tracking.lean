import Delegation.Dialogue
import Delegation.Choice

/-!
Live evidence. At every review all cuts refer to the *current* state.
After j comparisons the hidden integer may advance by any amount in
[0, gap j]. Symmetric drift ±s on the integers is represented by adding
s to the coordinate system on each step and setting the gap to 2*s.
The resource grammar allows fixed calendars, shared budgets, and delay
that depends on the number of comparisons.
-/
namespace Delegation.Rounds.Live

inductive Calendar where
  | deploy (tolerance : Nat)
  | step (cap : Nat) (gap : Nat → Nat) (after : Nat → Calendar)

def Good : Calendar → Dialogue → Nat → Prop
  | .deploy t, .done a, x => x ≤ a+t ∧ a ≤ x+t
  | .step b gap next, .review qs branch, x =>
    qs.length ≤ b ∧ ∀ y, x ≤ y → y ≤ x + gap qs.length →
      Good (next qs.length) (branch (raw x qs)) y
  | _, _, _ => False

def Works (c : Calendar) (p : Dialogue) (low n : Nat) : Prop :=
  ∀ x, low ≤ x → x < low + n → Good c p x

def cap : Calendar → Nat
  | .deploy t => 2*t+1
  | .step b gap next =>
    (greatest (fun j => (j+1)*(cap (next j) - gap j)) b).1

/-- If the domain exceeds (b+1)*w, some w+1 consecutive states have
the same *entire* reply vector. Find it among b+1 consecutive blocks. -/
theorem plateau (qs : List Nat) (low w : Nat) :
    ∃ z, low ≤ z ∧ z+w ≤ low+(qs.length+1)*w ∧
      ∀ x, z ≤ x → x ≤ z+w → raw x qs = raw z qs := by
  have someLevel : ∃ i, i ≤ qs.length ∧
      rank (low+i*w) qs = rank (low+(i+1)*w) qs := by
    apply Classical.byContradiction
    intro no
    have grows (i : Nat) (hi : i ≤ qs.length+1) : i ≤ rank (low+i*w) qs := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have ne : rank (low+i*w) qs ≠ rank (low+(i+1)*w) qs :=
          fun eq => no ⟨i,by omega,eq⟩
        have mono := rank_mono (show low+i*w ≤ low+(i+1)*w by rw [Nat.succ_mul]; omega) qs
        have := ih (by omega)
        omega
    have h := grows (qs.length+1) (Nat.le_refl _)
    have := rank_le (low+(qs.length+1)*w) qs
    omega
  obtain ⟨i,h,eq⟩ := someLevel
  have le : (i+1)*w ≤ (qs.length+1)*w := Nat.mul_le_mul_right w (Nat.succ_le_succ h)
  rw [Nat.succ_mul i w] at le eq
  refine ⟨low+i*w,by omega,by omega,?_⟩
  intro x lo hi
  apply (raw_iff _ _ _).mpr
  have a := rank_mono lo qs
  have b := rank_mono (show x ≤ low+(i*w+w) by omega) qs
  omega

theorem necessary (c : Calendar) (p : Dialogue) (low n : Nat)
    (ok : Works c p low n) : n ≤ cap c := by
  induction c generalizing low n p with
  | deploy t =>
    by_cases h : n = 0
    · exact h ▸ Nat.zero_le _
    have left := ok low (Nat.le_refl _) (by omega)
    have right := ok (low+n-1) (by omega) (by omega)
    cases p <;> simp only [Good,cap] at * <;> omega
  | step b gap next ih =>
    by_cases h : n = 0
    · exact h ▸ Nat.zero_le _
    have first := ok low (Nat.le_refl _) (by omega)
    cases p with
    | done a => exact False.elim first
    | review qs branch =>
      let w := cap (next qs.length) - gap qs.length
      have bound : (qs.length+1)*w ≤ cap (.step b gap next) :=
        (greatest_spec (fun j => (j+1)*(cap (next j) - gap j)) b).2.2 qs.length first.1
      apply Nat.le_trans _ bound
      apply Nat.le_of_not_lt
      intro small
      obtain ⟨z,hz,tail,eq⟩ := plateau qs low w
      have bad : w + gap qs.length + 1 ≤ cap (next qs.length) := by
        apply ih qs.length (branch (raw z qs)) z
        intro y lo hi
        let x := min y (z+w)
        have xl : z ≤ x := by unfold x; omega
        have xu : x ≤ z+w := by unfold x; omega
        have step := ok x (by omega) (by omega)
        rw [Good,eq _ xl xu] at step
        exact step.2 y (by unfold x; omega) (by unfold x; omega)
      unfold w at bad
      omega

/-- The budget policy is fixed up front. Only the locations of the
cuts adapt to observations. A fresh observation can absorb earlier drift. -/
def track : Calendar → Nat → Dialogue
  | .deploy t, low => .done (low+t)
  | .step b gap next, low =>
    let j := (greatest (fun k => (k+1)*(cap (next k) - gap k)) b).2
    let w := cap (next j) - gap j
    .review (grid low w j) (fun bits => track (next j) (low + bits.count true*w))

theorem sufficient (c : Calendar) (low n : Nat) (h : n ≤ cap c) :
    Works c (track c low) low n := by
  induction c generalizing low n with
  | deploy t =>
    intro x lo hi
    simp only [cap] at h
    simp only [track,Good]
    omega
  | step b gap next ih =>
    let f := fun k => (k+1)*(cap (next k) - gap k)
    let j := (greatest f b).2
    let w := cap (next j) - gap j
    have sel := greatest_spec f b
    have csize : cap (.step b gap next) = (j+1)*w := sel.2.1
    rw [csize] at h
    intro x lo hi
    have cell := grid_cell (b := j) (width := w) lo (by omega)
    dsimp only at cell
    have pos : 0 < w := by omega
    rw [track,Good]
    rw [grid_size,count_eq_rank]
    refine ⟨sel.1,?_⟩
    intro y ly hy
    apply ih j (low + rank x (grid low w j) * w) (cap (next j)) (Nat.le_refl _)
    · omega
    · have width_eq : w + gap j = cap (next j) := by unfold w at *; omega
      change y ≤ x + gap j at hy
      omega

theorem frontier (c : Calendar) (low n : Nat) :
    (∃ p, Works c p low n) ↔ n ≤ cap c :=
  ⟨fun ⟨p,h⟩ => necessary c p low n h,fun h => ⟨_,sufficient c low n h⟩⟩

end Delegation.Rounds.Live
