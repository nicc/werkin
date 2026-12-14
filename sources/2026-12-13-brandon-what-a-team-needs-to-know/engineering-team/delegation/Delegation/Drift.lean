import Delegation.Dialogue

/-!
A frozen snapshot and a moving target. The comparisons are about x.
At deployment, any integer within distance s of x may be the target.
One setting must be within tolerance t for all those possibilities.
Natural guesses suffice. The target itself may be signed.
-/
namespace Delegation.Rounds

def Covers (x s t a : Nat) : Prop :=
  ∀ y : Int, (x : Int) - s ≤ y → y ≤ (x : Int) + s →
    (a : Int) - t ≤ y ∧ y ≤ (a : Int) + t

theorem covers_iff (x s t a : Nat) :
    Covers x s t a ↔ x+s ≤ a+t ∧ a+s ≤ x+t := by
  constructor
  · intro h
    have lo := h ((x : Int) - s) (by omega) (by omega)
    have hi := h ((x : Int) + s) (by omega) (by omega)
    omega
  · intro h y lo hi
    omega

def Robust (p : Dialogue) (r b n s t : Nat) : Prop :=
  ∀ x, x < n → Covers x s t (guess x p) ∧ (sizes x p).length ≤ r ∧ (sizes x p).sum ≤ b

def width (s t : Nat) := 2*(t-s)+1

/-- Convert one decision into its interval of possible nominal inputs.
Truncation at zero can create repetitions. We only need coverage. -/
def band (s t a : Nat) : List Nat :=
  (List.range (width s t)).map fun j => a+j-(t-s)

theorem band_mem {x s t a : Nat} (h : Covers x s t a) : x ∈ band s t a := by
  have := (covers_iff _ _ _ _).mp h
  unfold band width
  apply List.mem_map.mpr
  exact ⟨x + (t-s) - a,List.mem_range.mpr (by omega),by omega⟩

theorem robust_necessary {p : Dialogue} {r b n s t : Nat} (ok : Robust p r b n s t) :
    n ≤ power (batches r b) * width s t := by
  have size := many_bound (possible r b p) (band s t) (width s t) (by intro x; simp [band])
  apply Nat.le_trans _ (Nat.le_trans size (Nat.mul_le_mul_right _ (possible_bound r b p)))
  apply Color.size_of_prefix
  intro x hx
  obtain ⟨cover,rounds,budget⟩ := ok x hx
  exact List.mem_flatMap.mpr ⟨_,possible_mem _ _ _ _ rounds budget,band_mem cover⟩

/-- At a leaf choose the center of a whole tolerable block instead of
spending the review budget identifying the exact nominal value. -/
def aim (s t : Nat) : (bs : List Nat) → Nat → Session bs
  | [], low => .done (low + (t-s))
  | b::bs, low =>
    let w := power bs * width s t
    .batch (grid low w b) (by rw [grid_size]; exact Nat.le_refl _)
      (fun i => aim s t bs (low + i*w))

theorem aim_correct (s t : Nat) (st : s ≤ t) (bs : List Nat) (low x : Nat)
    (lo : low ≤ x) (hi : x < low + power bs * width s t) :
    Covers x s t (run x (aim s t bs low)) := by
  induction bs generalizing low with
  | nil =>
    rw [covers_iff]
    simp only [power,Nat.one_mul,width] at hi
    change x+s ≤ low+(t-s)+t ∧ low+(t-s)+s ≤ x+t
    omega
  | cons b bs ih =>
    rw [power,Nat.mul_assoc] at hi
    have cell := grid_cell (b := b) (width := power bs * width s t) lo hi
    rw [aim,run]
    exact ih _ cell.1 cell.2

/-- The exact robust feasibility frontier, including the empty domain. -/
theorem drift_frontier (r b n s t : Nat) :
    (∃ p, Robust p r b n s t) ↔
    n = 0 ∨ (s ≤ t ∧ n ≤ power (batches r b) * width s t) := by
  constructor
  · rintro ⟨p,ok⟩
    by_cases empty : n = 0
    · exact Or.inl empty
    · have edge := (covers_iff _ _ _ _).mp (ok 0 (by omega)).1
      exact Or.inr ⟨by omega,robust_necessary ok⟩
  · rintro (rfl|⟨st,len⟩)
    · exact ⟨.done 0,by intro x hx; omega⟩
    · let plan := aim s t (batches r b) 0
      refine ⟨install plan, ?_⟩
      intro x hx
      obtain ⟨eq,l,hb⟩ := install_spec plan x
      rw [eq,l,length_batches]
      exact ⟨aim_correct s t st _ _ _ (Nat.zero_le _) (by omega),
        Nat.le_refl _,Nat.le_trans hb (budget_batches _ _)⟩

/-- Even recovering the entire snapshot cannot defeat an age bound
larger than the allowed setting error. -/
theorem too_old {n s t : Nat} (nonempty : 0 < n) (late : t < s) (r b : Nat) :
    ¬ ∃ p, Robust p r b n s t := by
  rw [drift_frontier]
  omega

/-- One unit of drift for each scheduled review cycle. All information
comes from the same frozen snapshot. Exactly three cycles work. -/
theorem only_three_cycles (r : Nat) :
    (∃ p, Robust p r 6 81 r 4) ↔ r = 3 := by
  rw [drift_frontier]
  by_cases h : r ≤ 4
  · have options : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl <;> decide
  · omega

theorem snapshot_capacities :
    (List.range 5).map (fun r => power (batches r 6) * width r 4) =
      [9,49,80,81,36] := by decide

end Delegation.Rounds
