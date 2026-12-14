import Delegation.Rebuild

/-! Data-dependent information needs. Sweep the cube once to find
the entire interval of admissible anchor values. -/
namespace Delegation.Interaction
open Fingerprint

def peak {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | x::xs => max (f x) (peak f xs)

def floorAt {X : Type} (m : Nat) (f : X → Nat) : List X → Nat
  | [] => m
  | x::xs => min (f x) (floorAt m f xs)

theorem peak_le {X : Type} (f : X → Nat) (xs : List X) (z : Nat) :
    peak f xs ≤ z ↔ ∀ x, x ∈ xs → f x ≤ z := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak,Nat.max_le,ih]

theorem le_floor {X : Type} (m : Nat) (f : X → Nat) (xs : List X) (z : Nat) :
    z ≤ floorAt m f xs ↔ z ≤ m ∧ ∀ x, x ∈ xs → z ≤ f x := by
  induction xs with
  | nil => simp [floorAt]
  | cons x xs ih =>
    simp only [floorAt,Nat.le_min,ih,List.forall_mem_cons]
    exact ⟨fun ⟨l,k,r⟩ => ⟨k,l,r⟩,fun ⟨k,l,r⟩ => ⟨l,k,r⟩⟩

theorem alt_sign (n : Nat) (x : Bits n) (d : Int) :
    alt n x d = if alt n x 1 = 1 then d else -d := by
  have dichotomy : ∀ k (u : Bits k), (∀ a, alt k u a = a) ∨ (∀ a, alt k u a = -a) := by
    intro k
    induction k with
    | zero => intro _; exact Or.inl (fun _ => rfl)
    | succ k ih =>
      intro u
      change Bool × Bits k at u
      obtain ⟨v,u⟩ := u
      cases v
      · exact ih u
      · rcases ih u with h|h
        · right; intro a; rw [alt,h]
        · left; intro a; rw [alt,h,Int.neg_neg]
  rcases dichotomy n x with h|h <;> simp [h] <;> decide

def cap (n : Nat) (ds : Deck (n+1)) := ds 0 (zero n)

def lowCell (n : Nat) (ds : Deck (n+1)) (x : Bits (n+1)) :=
  if alt (n+1) x 1 = 1 then (-(read _ ds 0 x)).toNat else 0

def highCell (n : Nat) (ds : Deck (n+1)) (x : Bits (n+1)) :=
  if alt (n+1) x 1 = 1 then cap n ds else (read _ ds 0 x).toNat

def low (n : Nat) (ds : Deck (n+1)) := peak (lowCell n ds) (Bits.all _)
def high (n : Nat) (ds : Deck (n+1)) := floorAt (cap n ds) (highCell n ds) (Bits.all _)
def width (n : Nat) (ds : Deck (n+1)) := high n ds - low n ds + 1

theorem cell_iff (n : Nat) (f : Hist (n+1)) (z : Nat) (x : Bits (n+1))
    (le : z ≤ cap n (publish (n+1) f)) :
    0 ≤ read (n+1) (publish (n+1) f) z x ↔
      lowCell n (publish (n+1) f) x ≤ z ∧ z ≤ highCell n (publish (n+1) f) x := by
  let ds := publish (n+1) f
  have a := perturb (n+1) ds z 0 x
  have b := perturb (n+1) ds (f (zero (n+1))) 0 x
  unfold ds at *
  rw [read_true] at b
  rw [alt_sign] at a b
  unfold lowCell highCell
  split <;> split at a <;> split at b <;> omega

theorem cap_bound {n : Nat} (f : Hist (n+1)) {z : Nat}
    (h : Legal (n+1) (publish (n+1) f) z) : z ≤ cap n (publish (n+1) f) := by
  obtain ⟨g,same,eq⟩ := (legal_iff _ _ _).mp h
  rw [← published.mpr same,cap,first_sheet,← eq]
  exact Nat.le_add_right _ _

/-- Exact interval, computed only from the released marginals.
Realizability of the supplied deck is a precondition of this version. -/
theorem range_iff (n : Nat) (f : Hist (n+1)) (z : Nat) :
    Legal (n+1) (publish (n+1) f) z ↔
      low n (publish (n+1) f) ≤ z ∧ z ≤ high n (publish (n+1) f) := by
  rw [low,high,peak_le,le_floor]
  constructor
  · intro h
    have le := cap_bound f h
    have cell (x) := (cell_iff n f z x le).mp (h x)
    exact ⟨fun x _ => (cell x).1,le,fun x _ => (cell x).2⟩
  · rintro ⟨lo,cap,hi⟩ x
    exact (cell_iff n f z x cap).mpr ⟨lo x (Bits.complete x),hi x (Bits.complete x)⟩

theorem contains (n : Nat) (f : Hist (n+1)) :
    low n (publish (n+1) f) ≤ f (zero (n+1)) ∧ f (zero (n+1)) ≤ high n (publish (n+1) f) := by
  rw [← range_iff]
  intro x
  rw [read_true]
  omega

theorem anchor_iff (n : Nat) (f : Hist (n+1)) (z : Nat) :
    (∃ g, Agree (n+1) g f ∧ g (zero (n+1)) = z) ↔
      low n (publish (n+1) f) ≤ z ∧ z ≤ high n (publish (n+1) f) := by
  rw [← legal_iff,range_iff]

end Delegation.Interaction
