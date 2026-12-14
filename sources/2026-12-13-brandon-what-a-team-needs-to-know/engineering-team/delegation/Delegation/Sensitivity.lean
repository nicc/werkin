import Delegation.Supplement

/-!
How much can a specified decision statistic change while *every*
one-coordinate-deleted histogram remains fixed? The coefficient is
the count of marked even patterns minus the count of marked odd ones.
-/
namespace Delegation.Interaction
open Fingerprint

def tally (n : Nat) (p : Test n) (f : Hist n) := sum n (fun x => if p x then f x else 0)

def contrast : (n : Nat) → Test n → Int
  | 0, p => if p () then 1 else 0
  | n+1, p => contrast n (side p false) - contrast n (side p true)

theorem tally_step (n : Nat) (p : Test (n+1)) (f : Hist (n+1)) :
    tally (n+1) p f = tally n (side p false) (side f false) +
      tally n (side p true) (side f true) := rfl

/-- A linear identity for every Boolean decision, under a common
set of projections. Includes equality of policies that cancel out. -/
theorem response {n : Nat} {f g : Hist n} {d : Int} (fixed : Alternating n f g d) (p : Test n) :
    (tally n p f : Int) - tally n p g = d * contrast n p := by
  induction n generalizing d with
  | zero =>
    have diff : (f () : Int) - g () = d := fixed ()
    cases hp : p () <;> simp [tally,sum,contrast,hp,diff]
  | succ n ih =>
    have left : Alternating n (side f false) (side g false) d := fun x => fixed (false,x)
    have right : Alternating n (side f true) (side g true) (-d) := by
      intro x
      rw [alt_neg]
      exact fixed (true,x)
    have l := ih left (side p false)
    have r := ih right (side p true)
    rw [Int.neg_mul] at r
    rw [tally_step,tally_step,contrast,Int.mul_sub]
    omega

def Gap {n : Nat} (p : Test n) (f g : Hist n) :=
  ((tally n p f : Int) - tally n p g).natAbs

def maximum {n : Nat} (H : Nat) (p : Test (n+1)) := H/2^n * (contrast (n+1) p).natAbs

theorem upper {n H : Nat} (p : Test (n+1)) {f g : Hist (n+1)}
    (size : sum (n+1) f = H) (same : Agree (n+1) f g) : Gap p f g ≤ maximum H p := by
  have h := forced same
  have length := mass_bound h
  rw [size] at length
  rw [Gap,response h,Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ length

theorem attained {n : Nat} (H : Nat) (p : Test (n+1)) :
    ∃ f g, sum (n+1) f = H ∧ Agree (n+1) f g ∧ Gap p f g = maximum H p := by
  have high : H/2^n ≤ H/2^n := Nat.le_refl _
  have h := fiber_diff high (Nat.zero_le _)
  refine ⟨_,_,fiber_size high,invisible h,?_⟩
  rw [Gap,response h,Int.natAbs_mul]
  simp [maximum]

/-- Which observables are guaranteed exactly by the projections? -/
theorem identifiable {n : Nat} (H : Nat) (p : Test (n+1)) :
    (∀ f g, sum (n+1) f = H → Agree (n+1) f g → tally (n+1) p f = tally (n+1) p g) ↔
      H < 2^n ∨ contrast (n+1) p = 0 := by
  constructor
  · intro h
    obtain ⟨f,g,size,same,tight⟩ := attained H p
    rw [Gap,h _ _ size same,Int.sub_self,maximum] at tight
    have z : H/2^n * (contrast (n+1) p).natAbs = 0 := tight.symm
    rcases Nat.mul_eq_zero.mp z with h0|c
    · left
      have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mp (show H/2^n < 1 by omega)
      omega
    · exact Or.inr (Int.natAbs_eq_zero.mp c)
  · rintro (small|zero) f g size same
    · rw [(reconstruct_iff n H).mpr small f g size same]
    · have eq := response (forced same) p
      rw [zero,Int.mul_zero] at eq
      omega

/-- A test may involve all inputs and still have zero contrast.
Here the first bit chooses which of the other two matters. -/
def selection : Test 3 := fun (x,y,z,_) => if x then y else z

theorem selected_total (H : Nat) :
    ∀ f g, sum 3 f = H → Agree 3 f g → tally 3 selection f = tally 3 selection g :=
  (identifiable H selection).mpr (Or.inr (by decide))

end Delegation.Interaction
