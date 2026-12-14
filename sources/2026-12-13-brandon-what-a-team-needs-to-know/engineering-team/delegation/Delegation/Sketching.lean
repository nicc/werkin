import Delegation.Fingerprint

/-!
Quantifier order and the evaluation boundary. Small diagnostic reports can
handle fixed pairs, or an entire fixed suite simultaneously, while failing
on some future pair chosen after the report function is fixed.
-/
namespace Delegation.Fingerprint
open Distributed

def report (n k : Nat) (r : Rows n k) : Protocol Bool (Bits n) Bool :=
  relay true k (sketch n k r) (fun sent => .stop (fun _ own => decide (sketch n k r own = sent)))

theorem report_spec (n k : Nat) (r : Rows n k) (x y : Bits n) :
    output (Equality.check (Bits n)) (x,y) (report n k r) false =
      decide (sketch n k r x = sketch n k r y) ∧
    charge (Equality.check (Bits n)) (x,y) (report n k r) = k := by
  unfold report
  rw [relay_output,relay_charge]
  simp [output,charge,Equality.check]

theorem equal_always (n k : Nat) (r : Rows n k) (x : Bits n) :
    output (Equality.check (Bits n)) (x,x) (report n k r) false = true := by
  simp [(report_spec n k r x x).1]

/-- No fixed k-bit encoding is an exact equality certificate for arbitrary
n-bit configurations when k < n. -/
theorem collision {n k : Nat} (lt : k < n) (f : Bits n → Bits k) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  classical
  apply Classical.byContradiction
  intro bad
  have distinct : (Bits.all n).Pairwise (fun x y => f x ≠ f y) :=
    (Bits.distinct n).imp (fun {a b} ne eq => bad ⟨a,b,ne,eq⟩)
  have bound := Bits.injection_bound f distinct
  rw [Bits.size] at bound
  exact (Nat.not_le_of_lt lt) (Counting.two_reflect bound)

theorem after_seed {n k : Nat} (lt : k < n) (r : Rows n k) :
    ∃ x y, x ≠ y ∧ output (Equality.check (Bits n)) (x,y) (report n k r) false = true := by
  obtain ⟨x,y,ne,eq⟩ := collision lt (sketch n k r)
  exact ⟨x,y,ne,by simp [(report_spec n k r x y).1,eq]⟩

theorem sum_mono (n : Nat) {f g : Bits n → Nat} (h : ∀ x, f x ≤ g x) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    simp only [sum]
    exact Nat.add_le_add (ih (fun u => h (false,u))) (ih (fun u => h (true,u)))

theorem trials_mono (n k : Nat) {f g : Rows n k → Nat} (h : ∀ r, f r ≤ g r) :
    trials n k f ≤ trials n k g := by
  induction k with
  | zero => exact h ()
  | succ k ih =>
    simp only [trials]
    exact sum_mono n (fun m => ih (fun r => h (m,r)))

theorem trials_add (n k : Nat) (f g : Rows n k → Nat) :
    trials n k (fun r => f r + g r) = trials n k f + trials n k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [trials]
    have h := fun m => ih (fun r => f (m,r)) (fun r => g (m,r))
    exact (sum_congr h).trans (sum_add n _ _)

/-- Each entry is a regression pair which must remain distinguishable.
Counting misses, rather than a probability of a union, also allows
duplicate and correlated entries. -/
def errors (n k : Nat) : List (Bits n × Bits n) → Rows n k → Nat
  | [], _ => 0
  | (x,y) :: rest, r =>
    (if sketch n k r x = sketch n k r y then 1 else 0) + errors n k rest r

theorem total_errors (n k : Nat) (suite : List (Bits n × Bits n))
    (diff : ∀ p, p ∈ suite → p.1 ≠ p.2) :
    2^k * trials n k (errors n k suite) = suite.length * (2^n)^k := by
  induction suite with
  | nil => simp [show errors n k [] = (fun _ => 0) from rfl,samples]
  | cons pair rest ih =>
    rcases pair with ⟨x,y⟩
    have ne : x ≠ y := diff _ List.mem_cons_self
    have tail := ih (fun p mem => diff p (List.mem_cons_of_mem _ mem))
    change 2^k * trials n k (fun r =>
      (if sketch n k r x = sketch n k r y then 1 else 0) + errors n k rest r) = _
    rw [trials_add,Nat.mul_add,tail,List.length_cons,Nat.succ_mul]
    exact (congrArg (· + rest.length * (2^n)^k) (miss_rate n k x y ne)).trans (Nat.add_comm _ _)

theorem clear_iff (n k : Nat) (r : Rows n k) (suite : List (Bits n × Bits n)) :
    errors n k suite r = 0 ↔ ∀ p, p ∈ suite → sketch n k r p.1 ≠ sketch n k r p.2 := by
  induction suite with
  | nil => simp [errors]
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    by_cases h : sketch n k r x = sketch n k r y <;> simp [errors,h,ih]

/-- A *deterministic* k-bit report that handles every pair in a predeclared
suite exists as soon as its number of required distinctions is below 2^k.
No assumption about independence between pairs. -/
theorem suite_fits (n k : Nat) (suite : List (Bits n × Bits n))
    (diff : ∀ p, p ∈ suite → p.1 ≠ p.2) (small : suite.length < 2^k) :
    ∃ r, ∀ p, p ∈ suite → sketch n k r p.1 ≠ sketch n k r p.2 := by
  apply Classical.byContradiction
  intro bad
  have ge : ∀ r, 1 ≤ errors n k suite r := by
    intro r
    apply Nat.pos_of_ne_zero
    intro eq
    exact bad ⟨r,(clear_iff _ _ _ _).mp eq⟩
  have lb := trials_mono n k ge
  rw [samples,Nat.mul_one] at lb
  have bound := Nat.mul_le_mul_left (2^k) lb
  rw [total_errors n k suite diff] at bound
  have pos : 0 < (2^n)^k := Nat.pow_pos (Nat.two_pow_pos _)
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right small pos) bound

/-- A perfect score on any such suite coexists with a future blind spot. -/
theorem perfect_yet_incomplete {n k : Nat} (lt : k < n) (suite : List (Bits n × Bits n))
    (diff : ∀ p, p ∈ suite → p.1 ≠ p.2) (small : suite.length < 2^k) :
    ∃ r, (∀ p, p ∈ suite → sketch n k r p.1 ≠ sketch n k r p.2) ∧
      ∃ x y, x ≠ y ∧ sketch n k r x = sketch n k r y := by
  obtain ⟨r,ok⟩ := suite_fits n k suite diff small
  exact ⟨r,ok,collision lt _⟩

end Delegation.Fingerprint
