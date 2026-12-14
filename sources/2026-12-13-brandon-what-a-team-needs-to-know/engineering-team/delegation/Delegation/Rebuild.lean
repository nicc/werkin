import Delegation.Sensitivity

/-!
An actual decoder. Reconstruct every cell by repeatedly subtracting
one known neighbor from a projected count. Negative intermediate
counts rule out a proposed all-zero count. Decks use only the indexed
projections. Off-range positions carry no information.
-/
namespace Delegation.Interaction
open Fingerprint

abbrev Deck (n : Nat) := Nat → Bits (n-1) → Nat

def publish : (n : Nat) → Hist n → Deck n
  | 0, _ => fun _ _ => 0
  | n+1, f => fun i x => if i < n+1 then project n f i x else 0

theorem published {n : Nat} {f g : Hist n} :
    publish n f = publish n g ↔ Agree n f g := by
  cases n with
  | zero => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | succ n =>
    constructor
    · intro eq i hi
      funext x
      have h := congrFun (congrFun eq i) x
      simpa only [publish,if_pos hi] using h
    · intro same
      funext i x
      by_cases hi : i < n+1
      · simp only [publish,if_pos hi,same i hi]
      · simp only [publish,if_neg hi]

def restrict : (n : Nat) → Deck (n+1) → Deck n
  | 0, _ => fun _ _ => 0
  | _+1, ds => fun i x => ds (i+1) (false,x)

theorem smaller (n : Nat) (f : Hist (n+1)) :
    restrict n (publish (n+1) f) = publish n (side f false) := by
  cases n with
  | zero => rfl
  | succ n =>
    funext i t
    simp only [restrict,publish,Nat.succ_lt_succ_iff]
    rfl

theorem first_sheet (n : Nat) (f : Hist (n+1)) (x : Bits n) :
    publish (n+1) f 0 x = f (false,x) + f (true,x) := by
  simp only [publish,if_pos (Nat.zero_lt_succ _),project,place]

def read : (n : Nat) → Deck n → Int → Bits n → Int
  | 0, _, z, _ => z
  | n+1, ds, z, (false,x) => read n (restrict n ds) z x
  | n+1, ds, z, (true,x) => (ds 0 x : Int) - read n (restrict n ds) z x

theorem read_origin (n : Nat) (ds : Deck n) (z : Int) :
    read n ds z (zero n) = z := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _

theorem read_true (n : Nat) (f : Hist n) (x : Bits n) :
    read n (publish n f) (f (zero n)) x = (f x : Int) := by
  induction n with
  | zero =>
    have eq : x = zero 0 := Subsingleton.elim (α := Unit) _ _
    rw [eq]; rfl
  | succ n ih =>
    change Bool × Bits n at x
    rcases x with ⟨b,x⟩
    have sub := ih (side f false) x
    change read n (publish n (side f false)) (f (zero (n+1))) x = (f (false,x) : Int) at sub
    cases b
    · rw [read,smaller,sub]
    · rw [read,smaller,sub,first_sheet]
      omega

theorem perturb (n : Nat) (ds : Deck n) (a b : Int) (x : Bits n) :
    read n ds a x - read n ds b x = alt n x (a-b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨u,x⟩ := x
    have sub := ih (restrict n ds) x
    cases u
    · exact sub
    · rw [read,read,alt]
      omega

def rebuild (n : Nat) (ds : Deck n) (z : Nat) : Hist n :=
  fun x => (read n ds z x).toNat

def Legal (n : Nat) (ds : Deck n) (z : Nat) := ∀ x, 0 ≤ read n ds z x

theorem rebuild_known (n : Nat) (f : Hist n) :
    rebuild n (publish n f) (f (zero n)) = f := by
  funext x
  rw [rebuild,read_true,Int.toNat_ofNat]

theorem realized {n : Nat} (f : Hist n) {z : Nat} (h : Legal n (publish n f) z) :
    Agree n (rebuild n (publish n f) z) f ∧
    rebuild n (publish n f) z (zero n) = z := by
  refine ⟨?_,by rw [rebuild,read_origin,Int.toNat_ofNat]⟩
  apply invisible (d := (z : Int) - f (zero n))
  intro x
  rw [rebuild,Int.toNat_of_nonneg (h x),← perturb n (publish n f),read_true]

/-- Exact candidate set under valid marginals. -/
theorem legal_iff (n : Nat) (f : Hist n) (z : Nat) :
    Legal n (publish n f) z ↔ ∃ g, Agree n g f ∧ g (zero n) = z := by
  constructor
  · intro h
    exact ⟨_,realized f h⟩
  · rintro ⟨g,h,rfl⟩
    intro x
    rw [← published.mpr h,read_true]
    omega

end Delegation.Interaction
