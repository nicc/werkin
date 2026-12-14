import Delegation.Quorum
import Delegation.Choice

namespace Delegation.Window

theorem credit_ratio {a b : Nat} (le : a ≤ b) (xs : List Nat) :
    a*credits b xs ≤ b*credits a xs := by
  induction xs with
  | nil => simp [credits]
  | cons x xs ih =>
    rw [credits,credits,Nat.mul_add,Nat.mul_add]
    apply Nat.add_le_add _ ih
    by_cases h : x ≤ a
    · rw [Nat.min_eq_right h,Nat.min_eq_right (Nat.le_trans h le)]
      exact Nat.mul_le_mul_right _ le
    · rw [Nat.min_eq_left (by omega : a ≤ x),Nat.mul_comm b a]
      exact Nat.mul_le_mul_left a (Nat.min_le_left _ _)

theorem credit_down {a b k : Nat} {xs : List Nat} (le : a ≤ b)
    (ok : k*b ≤ credits b xs) : k*a ≤ credits a xs := by
  by_cases h : b = 0
  · rw [show a = 0 by omega,Nat.mul_zero]; exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
  apply Nat.le_trans _ (credit_ratio le xs)
  rw [show b*(k*a) = a*(k*b) by ac_rfl]
  exact Nat.mul_le_mul_left a ok

def candidate (k : Nat) (bs : List Nat) (j : Nat) :=
  if k*j ≤ credits j bs then j else 0

def upper (n k : Nat) (bs : List Nat) := (greatest (candidate k bs) n).1
def lower (n k : Nat) (bs : List Nat) := n - upper n (bs.length+1-k) (tokens n bs)

theorem upper_spec (n k : Nat) (bs : List Nat) :
    upper n k bs ≤ n ∧ k*upper n k bs ≤ credits (upper n k bs) bs := by
  have sel := greatest_spec (candidate k bs) n
  unfold upper
  rw [sel.2.1]
  unfold candidate
  split
  · exact ⟨sel.1,by assumption⟩
  · simp

theorem upper_iff (n k m : Nat) (bs : List Nat) :
    m ≤ upper n k bs ↔ m ≤ n ∧ k*m ≤ credits m bs := by
  constructor
  · intro le
    have top := upper_spec n k bs
    exact ⟨Nat.le_trans le top.1,credit_down le top.2⟩
  · rintro ⟨le,ok⟩
    have best := (greatest_spec (candidate k bs) n).2.2 m le
    rw [candidate,if_pos ok] at best
    exact best

/-- There are no holes between the two extremal counts. -/
theorem interval {n : Nat} {bs : List Nat} (valid : Valid n bs) (k m : Nat) :
    Possible n k bs m ↔ lower n k bs ≤ m ∧ m ≤ upper n k bs := by
  have dual := upper_iff n (bs.length+1-k) (n-m) (tokens n bs)
  rw [exact,upper_iff]
  unfold Checks lower
  constructor
  · rintro ⟨_,cut,yes,no⟩
    have := dual.mpr ⟨Nat.sub_le _ _,no⟩
    exact ⟨by omega,cut,yes⟩
  · rintro ⟨lo,cut,yes⟩
    exact ⟨valid,cut,yes,(dual.mp (by omega)).2⟩

theorem ordered {n : Nat} {bs : List Nat} (valid : Valid n bs) (k : Nat) :
    lower n k bs ≤ upper n k bs := by
  obtain ⟨xs,same⟩ := realize valid
  have h := (interval valid k _).mp ⟨xs,same,rfl⟩
  exact Nat.le_trans h.1 h.2

theorem endpoints {n : Nat} {bs : List Nat} (valid : Valid n bs) (k : Nat) :
    Possible n k bs (lower n k bs) ∧ Possible n k bs (upper n k bs) :=
  ⟨(interval valid _ _).mpr ⟨Nat.le_refl _,ordered valid _⟩,
   (interval valid _ _).mpr ⟨ordered valid _,Nat.le_refl _⟩⟩

/-- Three-way release decision. Validate the input counts first. -/
inductive Verdict where
  | pass | fail | align
  deriving DecidableEq, Repr

def verdict (n k z : Nat) (bs : List Nat) : Verdict :=
  if upper n k bs ≤ z then .pass
  else if z < lower n k bs then .fail else .align

def Ambiguous (n k z : Nat) (bs : List Nat) :=
  ∃ x y, margins n x = bs ∧ margins n y = bs ∧ misses n k x ≤ z ∧ z < misses n k y

theorem pass_iff {n : Nat} {bs : List Nat} (valid : Valid n bs) (k z : Nat) :
    verdict n k z bs = .pass ↔ ∀ xs, margins n xs = bs → misses n k xs ≤ z := by
  constructor
  · intro pass xs same
    have ub := ((interval valid k _).mp ⟨xs,same,rfl⟩).2
    unfold verdict at pass
    split at pass
    · omega
    · split at pass <;> contradiction
  · intro h
    obtain ⟨xs,same,high⟩ := (endpoints valid k).2
    rw [verdict,if_pos (high ▸ h xs same)]

theorem fail_iff {n : Nat} {bs : List Nat} (valid : Valid n bs) (k z : Nat) :
    verdict n k z bs = .fail ↔ ∀ xs, margins n xs = bs → z < misses n k xs := by
  constructor
  · intro fail xs same
    have lb := ((interval valid k _).mp ⟨xs,same,rfl⟩).1
    unfold verdict at fail
    split at fail
    · contradiction
    · split at fail
      · omega
      · contradiction
  · intro h
    obtain ⟨xs,same,low⟩ := (endpoints valid k).1
    have lt : z < lower n k bs := low ▸ h xs same
    have := ordered valid k
    rw [verdict,if_neg (by omega),if_pos lt]

theorem align_iff {n : Nat} {bs : List Nat} (valid : Valid n bs) (k z : Nat) :
    verdict n k z bs = .align ↔ Ambiguous n k z bs := by
  constructor
  · intro cases
    obtain ⟨x,ex,mx⟩ := (endpoints valid k).1
    obtain ⟨y,ey,my⟩ := (endpoints valid k).2
    unfold verdict at cases
    split at cases
    · contradiction
    · split at cases
      · contradiction
      · exact ⟨x,y,ex,ey,by omega,by omega⟩
  · rintro ⟨x,y,ex,ey,mx,my⟩
    cases h : verdict n k z bs with
    | pass => have := (pass_iff valid k z).mp h y ey; omega
    | fail => have := (fail_iff valid k z).mp h x ex; omega
    | align => rfl

theorem knife_edge {n : Nat} {bs : List Nat} (valid : Valid n bs) {k z : Nat}
    (need : verdict n k z bs = .align) :
    Possible n k bs z ∧ Possible n k bs (z+1) := by
  unfold verdict at need
  split at need
  · contradiction
  · split at need
    · contradiction
    · rw [interval valid,interval valid]; omega

end Delegation.Window
