import Delegation.Sketching
import Delegation.Parity

/-!
A table is a finite histogram over the binary cube. For every omitted
coordinate we can read every entry of the projected histogram. Exactly
one signed integer can remain hidden.
-/
namespace Delegation.Interaction
open Fingerprint

abbrev Hist (n : Nat) := Bits n → Nat
abbrev Test (n : Nat) := Bits n → Bool

def side {X : Type} {n : Nat} (f : Bits (n+1) → X) (b : Bool) : Bits n → X :=
  fun u => f (b,u)

/-- Zero-based coordinate insertion. The index is bounded at use sites. -/
def place : (n : Nat) → Nat → Bool → Bits n → Bits (n+1)
  | _, 0, b, x => (b,x)
  | 0, _+1, b, _ => (b,())
  | n+1, i+1, b, (v,x) => (v,place n i b x)

def project (n : Nat) (h : Hist (n+1)) (i : Nat) (x : Bits n) :=
  h (place n i false x) + h (place n i true x)

def Agree : (n : Nat) → Hist n → Hist n → Prop
  | 0, _, _ => True
  | n+1, f, g => ∀ i, i < n+1 → project n f i = project n g i

theorem decompose (n : Nat) (f g : Hist (n+1)) :
    Agree (n+1) f g ↔
      (∀ u : Bits n, f (false,u) + f (true,u) = g (false,u) + g (true,u)) ∧
      ∀ v, Agree n (side f v) (side g v) := by
  constructor
  · intro same
    refine ⟨fun u => by simpa only [project,place] using congrFun (same 0 (Nat.zero_lt_succ n)) u,?_⟩
    intro v
    cases n with
    | zero => trivial
    | succ n =>
      intro i hi
      funext x
      exact congrFun (same (i+1) (by omega)) (v,x)
  · rintro ⟨head,rest⟩ i hi
    funext x
    cases i with
    | zero => simpa only [project,place] using head x
    | succ i =>
      cases n with
      | zero => omega
      | succ n =>
        change Bool × Bits n at x
        rcases x with ⟨v,x⟩
        exact congrFun (rest v i (by omega)) x

def alt : (n : Nat) → Bits n → Int → Int
  | 0, _, d => d
  | n+1, (false,x), d => alt n x d
  | n+1, (true,x), d => -(alt n x d)

theorem alt_neg (n : Nat) (x : Bits n) (d : Int) :
    alt n x (-d) = -(alt n x d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool × Bits n at x
    rcases x with ⟨b,u⟩
    cases b <;> simp [alt,ih]

theorem alt_abs (n : Nat) (x : Bits n) (d : Int) :
    (alt n x d).natAbs = d.natAbs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool × Bits n at x
    rcases x with ⟨b,u⟩
    cases b <;> simp [alt,ih]

def offset (n : Nat) (f g : Hist n) : Int := (f (zero n) : Int) - g (zero n)
def Alternating (n : Nat) (f g : Hist n) (d : Int) :=
  ∀ x, (f x : Int) - g x = alt n x d

theorem forced {n : Nat} {f g : Hist n} (same : Agree n f g) :
    Alternating n f g (offset n f g) := by
  induction n with
  | zero =>
    intro x
    have eq : x = zero 0 := Subsingleton.elim (α := Unit) _ _
    rw [eq]; rfl
  | succ n ih =>
    obtain ⟨head,sides⟩ := (decompose n f g).mp same
    intro x
    change Bool × Bits n at x
    rcases x with ⟨b,u⟩
    have lower := ih (sides false) u
    change (f (false,u) : Int) - g (false,u) = alt n u (offset (n+1) f g) at lower
    cases b
    · exact lower
    · have eq := head u
      rw [alt]
      omega

theorem invisible {n : Nat} {f g : Hist n} {d : Int} (h : Alternating n f g d) : Agree n f g := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    apply (decompose n f g).mpr
    constructor
    · intro u
      have x := h (false,u)
      have y := h (true,u)
      change (f (false,u) : Int) - g (false,u) = alt n u d at x
      change (f (true,u) : Int) - g (true,u) = -(alt n u d) at y
      omega
    · intro v
      cases v
      · exact ih (d := d) (fun u => h (false,u))
      · apply ih (d := -d)
        intro u
        rw [alt_neg]
        exact h (true,u)

theorem kernel (n : Nat) (f g : Hist n) :
    Agree n f g ↔ ∃ d, Alternating n f g d :=
  ⟨fun same => ⟨_,forced same⟩,fun ⟨_,eq⟩ => invisible eq⟩

theorem same_mass {n : Nat} {f g : Hist (n+1)} (same : Agree (n+1) f g) :
    sum (n+1) f = sum (n+1) g := by
  rw [sum,sum,← sum_add,← sum_add]
  exact sum_congr ((decompose n f g).mp same).1

/-- Any single fully joint cell, e.g. the all-normal count, makes
the marginal family sufficient to reconstruct the entire histogram. -/
theorem one_cell {n : Nat} {f g : Hist n} (same : Agree n f g) (x : Bits n)
    (cell : f x = g x) : f = g := by
  have h := forced same
  have d := h x
  rw [cell,Int.sub_self] at d
  have z := alt_abs n x (offset _ f g)
  rw [← d] at z
  funext y
  have mag := alt_abs n y (offset _ f g)
  rw [← h] at mag
  omega

/-- Each opposing pair must have at least |d| total mass. All pairs
are disjoint, so every hidden unit costs 2^n samples in n+1 dimensions. -/
theorem mass_bound {n : Nat} {f g : Hist (n+1)} {d : Int}
    (altEq : Alternating (n+1) f g d) : d.natAbs ≤ sum (n+1) f / 2^n := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.mul_comm,← sum_const,sum.eq_2,← sum_add]
  apply sum_mono
  intro u
  have left := altEq (false,u)
  have right := altEq (true,u)
  change (f (false,u) : Int) - g (false,u) = alt n u d at left
  change (f (true,u) : Int) - g (true,u) = -(alt n u d) at right
  have abs := alt_abs n u d
  omega

end Delegation.Interaction
