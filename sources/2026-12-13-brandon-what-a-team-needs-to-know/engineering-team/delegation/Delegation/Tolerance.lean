import Delegation.LocalReport
import Delegation.Voting

/-!
Exact worst-case rate for an approximate event count, after all
one-coordinate-deleted tables have been published. The tolerated
absolute error is in observations, with no distribution assumptions.
-/
namespace Delegation.Interaction
open Fingerprint

def Fits (t a b : Nat) := a ≤ b+t ∧ b ≤ a+t

def GoodCodec {n k : Nat} (ds : Deck (n+1)) (p : Test (n+1)) (t : Nat)
    (encode : Hist (n+1) → Bits k) (display : Bits k → Nat) :=
  ∀ f, publish (n+1) f = ds → Fits t (tally (n+1) p f) (display (encode f))

def Approx {n : Nat} (ds : Deck (n+1)) (p : Test (n+1)) (t k : Nat) :=
  ∃ (encode : Hist (n+1) → Bits k) (display : Bits k → Nat), GoodCodec ds p t encode display

def block {n : Nat} (p : Test n) (t : Nat) :=
  2*t / (contrast n p).natAbs + 1

def compress {n : Nat} (ds : Deck (n+1)) (p : Test (n+1)) (t k z : Nat) : Bits k :=
  Bits.code k ((z-low n ds)/block p t)

def display {n : Nat} (ds : Deck (n+1)) (p : Test (n+1)) (t k : Nat) (msg : Bits k) :=
  let z := low n ds + Bits.value k msg * block p t
  let a := tally (n+1) p (rebuild (n+1) ds z)
  if 0 ≤ contrast (n+1) p then a+t else a-t

theorem display_ok {n k t : Nat} {ds : Deck (n+1)} {p : Test (n+1)}
    (room : width n ds ≤ 2^k * block p t) :
    GoodCodec ds p t (fun f => compress ds p t k (f (zero (n+1)))) (display ds p t k) := by
  intro f same
  have range := contains n f
  rw [same] at range
  let z := f (zero (n+1))
  let m := block p t
  let i := (z-low n ds)/m
  let y := low n ds + i*m
  have pos : 0 < m := Nat.zero_lt_succ _
  have delta : z-low n ds < width n ds := by unfold z width; omega
  have capacity : i < 2^k := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le delta room)
  have inside : low n ds ≤ y ∧ y ≤ z ∧ z < y + m := by
    have rem := Nat.mod_lt (z-low n ds) pos
    have split : i*m + (z-low n ds)%m = z-low n ds := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    unfold y
    change low n ds ≤ z ∧ z ≤ high n ds at range
    omega
  have allowed : Legal (n+1) (publish (n+1) f) y := by
    rw [range_iff,same]
    exact ⟨inside.1,Nat.le_trans inside.2.1 range.2⟩
  have result := realized f allowed
  rw [same] at result
  let g := rebuild (n+1) ds y
  have explanation : Agree (n+1) f g := published.mp (published.mpr result.1).symm
  have value := response (forced explanation) p
  have anchor : g (zero (n+1)) = y := result.2
  rw [offset,anchor] at value
  change (tally (n+1) p f : Int) - tally (n+1) p g =
    ((z : Int)-y) * contrast (n+1) p at value
  have abs := congrArg Int.natAbs value
  rw [Int.natAbs_mul] at abs
  have units : ((z : Int)-y).natAbs ≤ 2*t / (contrast (n+1) p).natAbs := by
    change _ ≤ m-1
    omega
  have total := Nat.le_trans (Nat.mul_le_mul_right _ units)
    (Nat.div_mul_le_self (2*t) (contrast (n+1) p).natAbs)
  rw [← abs] at total
  change Fits t _ (display ds p t k (Bits.code k i))
  rw [display,Bits.value_code k capacity]
  change Fits t _ (if 0 ≤ contrast (n+1) p then tally _ p g+t else tally _ p g-t)
  unfold Fits
  split
  · rename_i positive
    have := Int.mul_nonneg (show 0 ≤ (z : Int)-y by omega) positive
    omega
  · rename_i negative
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (z : Int)-y by omega)
      (show contrast (n+1) p ≤ 0 by omega)
    omega

/-- Two anchors separated by a whole block require distinct messages. -/
theorem must_split {n k t : Nat} {ds : Deck (n+1)} {p : Test (n+1)}
    (nonzero : contrast (n+1) p ≠ 0)
    {enc : Hist (n+1) → Bits k} {dec : Bits k → Nat} (ok : GoodCodec ds p t enc dec)
    {f g : Hist (n+1)} (hf : publish (n+1) f = ds) (hg : publish (n+1) g = ds)
    (separate : block p t ≤ ((f (zero (n+1)) : Int) - g (zero (n+1))).natAbs) :
    enc f ≠ enc g := by
  intro eq
  have a := ok f hf
  have b := ok g hg
  rw [eq] at a
  unfold Fits at a b
  have small : Gap p f g ≤ 2*t := by unfold Gap; omega
  have share := forced (published.mp (hf.trans hg.symm))
  rw [Gap,response share p,Int.natAbs_mul,offset] at small
  have pos : 0 < (contrast (n+1) p).natAbs := by omega
  have := (Nat.le_div_iff_mul_le pos).mpr small
  unfold block at separate
  omega

end Delegation.Interaction
