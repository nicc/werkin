import Delegation.External

/-!
A source which must tell us the outgoing bit from arrivals alone is
itself a delay line. No restriction is placed on its update algorithm.
-/
namespace Delegation.Queue
open Memory Rolling Bits

def source (n : Nat) : Machine (Bits n) Bool Bool where
  advance := shift n
  report x := peek n x (n-1)

theorem moved (n i : Nat) (x : Bits n) (b : Bool) (inside : i+1 < n) :
    peek n (shift n x b) (i+1) = peek n x i := by
  induction n generalizing b i with
  | zero => omega
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨h,x⟩ := x
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        change Bool × Bits n at x
        obtain ⟨v,x⟩ := x
        rfl
    | succ i =>
      rw [shift,peek,peek]
      exact ih i x h (by omega)

theorem follows (n i : Nat) (x : Bits n) (events : List Bool)
    (inside : i + events.length < n) :
    peek n (events.foldl (shift n) x) (i+events.length) = peek n x i := by
  induction events generalizing i x with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons,List.foldl_cons] at inside ⊢
    rw [show i+(bs.length+1) = i+1+bs.length by omega,
      ih (i+1) (shift n x b) (by omega),moved _ _ _ _ (by omega)]

theorem exposed {n i : Nat} (x : Bits n) (bound : i < n) :
    response (source n) x (List.replicate (n-1-i) false) = peek n x i := by
  let bs := List.replicate (n-1-i) false
  have eq : i + bs.length = n-1 := by simp [bs]; omega
  have valid := follows n i x bs (by omega)
  rw [eq] at valid
  exact valid

theorem lossless {n : Nat} {x y : Bits n} (eq : Equivalent (source n) x y) : x = y := by
  apply Bits.ext
  intro i hi
  rw [← exposed x hi,← exposed y hi]
  exact congrFun eq _

def Needs (n b : Nat) := ∃ write : Bits n → Bits b, Realizable (source n) write

theorem minimum (n b : Nat) : Needs n b ↔ n ≤ b := by
  constructor
  · rintro ⟨write,run,ok⟩
    have injective : (all n).Pairwise (fun x y => write x ≠ write y) :=
      (distinct n).imp (fun {_ _} ne eq => ne (lossless (minimal _ ok eq)))
    have total := injection_bound write injective
    rw [size] at total
    exact Counting.two_reflect total
  · intro room
    let f := fun x => tab b (peek n x)
    let read := fun x => tab n (peek b x)
    have id (x : Bits n) : read (f x) = x := by
      apply Bits.ext
      intro i hi
      rw [show read (f x) = tab n (peek b (tab b (peek n x))) from rfl,
        peek_tab _ _ hi,peek_tab _ _ (Nat.lt_of_lt_of_le hi room)]
    exact ⟨f,_,roundtrip (source n) f read (by intro s; rw [id]; rfl)⟩

/-- A one-bit output, a fourteen-bit monitor, a 121-bit stand-alone
monitor, and a 10,000-bit source if it must be built from scratch. -/
theorem shifted_cost :
    (¬ Rolling.Fits 10000 11 120 ∧ Rolling.Fits 10000 11 121) ∧
    (¬ Eviction.Fits 10000 11 13 ∧ Eviction.Fits 10000 11 14) ∧
    ¬ Needs 10000 9999 ∧ Needs 10000 10000 := by
  obtain ⟨solo,evict⟩ := Eviction.example_ten_thousand
  exact ⟨solo,evict,by rw [minimum]; decide,by rw [minimum]; decide⟩

end Delegation.Queue
