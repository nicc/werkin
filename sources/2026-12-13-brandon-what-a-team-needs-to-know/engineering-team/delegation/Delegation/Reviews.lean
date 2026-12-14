import Delegation.Color

/-!
Inferring an ordered preference from batched comparisons. In a round
all cuts are fixed before any answers arrive. Later rounds may depend
arbitrarily on earlier replies. No truthfulness/monotonicity claim about
real people is made. This model makes those assumptions explicit.
-/
namespace Delegation.Rounds

/-- The hidden value x passes exactly those thresholds t with t ≤ x. -/
def raw (x : Nat) (qs : List Nat) : List Bool := qs.map fun t => decide (t ≤ x)
def rank (x : Nat) : List Nat → Nat
  | [] => 0
  | t::qs => (if t ≤ x then 1 else 0) + rank x qs

theorem rank_le (x : Nat) (qs : List Nat) : rank x qs ≤ qs.length := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons t qs ih => rw [rank,List.length_cons]; split <;> omega

theorem rank_mono {x y : Nat} (le : x ≤ y) (qs : List Nat) : rank x qs ≤ rank y qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons t qs ih => simp only [rank]; split <;> split <;> omega

theorem raw_of_rank {x y : Nat} (le : x ≤ y) (qs : List Nat)
    (eq : rank x qs = rank y qs) : raw x qs = raw y qs := by
  induction qs with
  | nil => rfl
  | cons t qs ih =>
    have sub := rank_mono le qs
    simp only [rank] at eq
    have same : t ≤ x ↔ t ≤ y := by split at eq <;> split at eq <;> omega
    have tail : rank x qs = rank y qs := by simp [same] at eq; exact eq
    have e := ih tail
    simp [raw] at e
    simpa [raw,same] using e

/-- Even with unsorted or duplicate thresholds the entire reply vector
contains exactly the distinctions in a single integer from 0 to b. -/
theorem raw_iff (x y : Nat) (qs : List Nat) :
    raw x qs = raw y qs ↔ rank x qs = rank y qs := by
  constructor
  · induction qs with
    | nil => intro _; rfl
    | cons t qs ih =>
      intro eq
      change (decide (t ≤ x) :: raw x qs) = (decide (t ≤ y) :: raw y qs) at eq
      obtain ⟨d,tail⟩ := List.cons.inj eq
      have same : t ≤ x ↔ t ≤ y := by simpa using congrArg (· = true) d
      simp [rank,same,ih tail]
  · intro eq
    rcases Nat.le_total x y with le|le
    · exact raw_of_rank le qs eq
    · exact (raw_of_rank le qs eq.symm).symm

/-- A complete adaptive session. At each stage the size cap is public but
the chosen prototypes can depend on all previous feedback. -/
inductive Session : List Nat → Type where
  | done (guess : Nat) : Session []
  | batch {b : Nat} {bs : List Nat} (cuts : List Nat) (limit : cuts.length ≤ b)
      (after : Nat → Session bs) : Session (b::bs)

def run (x : Nat) : {bs : List Nat} → Session bs → Nat
  | _, .done guess => guess
  | _, .batch qs _ next => run x (next (rank x qs))

def power : List Nat → Nat
  | [] => 1
  | b::bs => (b+1) * power bs

theorem positive (bs : List Nat) : 0 < power bs := by
  induction bs with
  | nil => exact Nat.zero_lt_succ _
  | cons b bs ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

/-- Candidate outputs. Includes syntactically possible but unreachable replies. -/
def labels : {bs : List Nat} → Session bs → List Nat
  | _, .done guess => [guess]
  | _, .batch qs _ next => (List.range (qs.length+1)).flatMap (fun i => labels (next i))

theorem guess_mem {bs : List Nat} (p : Session bs) (x : Nat) : run x p ∈ labels p := by
  induction p with
  | done k => exact List.mem_cons_self
  | batch cuts cap next ih =>
    rw [labels,run]
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (rank_le x cuts)),ih _⟩

theorem many_bound {X Y : Type} (xs : List X) (f : X → List Y) (n : Nat)
    (bounded : ∀ x, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := bounded x
    omega

theorem capacity {bs : List Nat} (p : Session bs) : (labels p).length ≤ power bs := by
  induction p with
  | done k => exact Nat.le_refl _
  | @batch b bs cuts cap next ih =>
    rw [labels,power]
    apply Nat.le_trans (many_bound _ _ _ ih)
    rw [List.length_range]
    exact Nat.mul_le_mul_right _ (by omega)

def Solves {bs : List Nat} (p : Session bs) (n : Nat) : Prop := ∀ x, x < n → run x p = x

theorem necessary {bs : List Nat} {n : Nat} {p : Session bs} (works : Solves p n) :
    n ≤ power bs := by
  apply Nat.le_trans _ (capacity p)
  apply Color.size_of_prefix
  intro i lt
  exact works i lt ▸ guess_mem p i

/-- b cuts placed one block apart. -/
def grid (low width : Nat) : Nat → List Nat
  | 0 => []
  | b+1 => (low+width)::grid (low+width) width b

theorem grid_size (low width b : Nat) : (grid low width b).length = b := by
  induction b generalizing low with
  | zero => rfl
  | succ b ih => simp [grid,ih]

theorem before_grid (b low width x : Nat) (early : x < low) :
    rank x (grid low width b) = 0 := by
  induction b generalizing low with
  | zero => rfl
  | succ b ih =>
    rw [grid,rank,if_neg (by omega),ih _ (by omega)]

theorem grid_cell {x low width b : Nat}
    (lo : low ≤ x) (hi : x < low+(b+1)*width) :
    let start := low + rank x (grid low width b) * width
    start ≤ x ∧ x < start + width := by
  induction b generalizing low with
  | zero => simp [grid,rank]; simpa using And.intro lo hi
  | succ b ih =>
    simp only [grid,rank]
    by_cases h : low + width ≤ x
    · have upper : x < low + width + (b+1)*width := by
        rw [Nat.succ_mul (b+1)] at hi
        omega
      have sub := ih h upper
      simp only [if_pos h,Nat.add_mul,Nat.one_mul]
      dsimp only at sub
      omega
    · rw [if_neg h,before_grid _ _ _ _ (by omega)]
      simp
      omega

/-- Generated session, including all future context-dependent cuts. -/
def schedule : (bs : List Nat) → Nat → Session bs
  | [], low => .done low
  | b::bs, low =>
    .batch (grid low (power bs) b) (by rw [grid_size]; exact Nat.le_refl _)
      (fun i => schedule bs (low + i*power bs))

theorem schedule_correct (bs : List Nat) (low x : Nat)
    (lo : low ≤ x) (hi : x < low + power bs) :
    run x (schedule bs low) = x := by
  induction bs generalizing low with
  | nil =>
    change x < low + 1 at hi
    change low = x
    omega
  | cons b bs ih =>
    have cell := grid_cell (b := b) (width := power bs) lo hi
    rw [schedule,run]
    exact ih _ cell.1 cell.2

theorem session_iff (bs : List Nat) (n : Nat) :
    (∃ p : Session bs, Solves p n) ↔ n ≤ power bs := by
  constructor
  · rintro ⟨p,h⟩; exact necessary h
  · intro le
    exact ⟨schedule bs 0,fun x hx => schedule_correct bs 0 x (Nat.zero_le _) (by omega)⟩

theorem one_shot (b : Nat) : power [b] = b+1 := by simp [power]

theorem repeated (n b : Nat) : power (List.replicate n b) = (b+1)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,power,ih,Nat.pow_succ,Nat.mul_comm]

end Delegation.Rounds
