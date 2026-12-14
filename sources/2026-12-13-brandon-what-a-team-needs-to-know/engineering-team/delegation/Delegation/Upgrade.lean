import Delegation.Bridge

/-!
The same gap governs immediate support for every future threshold and
for arbitrary history-dependent policies. Changing a code after the fact
has a cost even when both steady-state memory sizes agree.
-/
namespace Delegation.Retool
open Thresholds

theorem full_information {n : Nat} {x y : Bits n} : SameFor n all x y ↔ x = y := by
  constructor
  · intro same
    apply Bits.ext
    have no : ¬Gap.Hole n all (0+1) := by
      rintro ⟨p,_,bare⟩
      exact Bool.false_ne_true (Eq.symm (bare (p+1) (by omega) (by omega)))
    exact fun i lt => Gap.determined no same i lt
  · rintro rfl
    exact same_code.mp rfl

theorem full_width {n g : Nat} {K : Keys} (largest : Gap.Largest n K g) :
    width n K all = 2^g := by
  obtain ⟨p,fits,bare⟩ := largest.1
  apply Nat.le_antisymm
  · obtain ⟨q,r,le,free,eq⟩ := witness_gap n K all
    rw [eq,show offset all q = all by rfl,every]
    apply Counting.two_mono
    apply Nat.le_of_not_gt
    intro lt
    exact largest.2 (Gap.shorter (r := r) ⟨q,le,free⟩ lt)
  · rw [← every g]
    exact from_gap all fits bare

theorem any_subset {n g : Nat} {K : Keys} (largest : Gap.Largest n K g) (b : Nat) :
    (∀ L, Upgrade n K L b) ↔ g ≤ b := by
  constructor
  · intro upgrade
    have bound := necessary (upgrade all)
    rw [full_width largest] at bound
    exact Counting.two_reflect bound
  · intro room L
    have bound : width n K all ≤ 2^b := by
      rw [full_width largest]
      exact Counting.two_mono room
    obtain ⟨send,read,agree⟩ := possible bound
    refine ⟨send,fun i msg => code n L (word n all (read i msg)),?_⟩
    intro x
    dsimp only
    rw [agree,full_information.mp (same_code.mp (all_labels _ _ (in_range n all x)))]

theorem charge {m b : Nat} (lo : 2^b < m) (hi : m ≤ 2^(b+1)) : digits m = b+1 := by
  have := (digits_iff _ _).mpr hi
  have : ¬ digits m ≤ b := fun le => Nat.not_lt_of_le ((digits_iff _ _).mp le) lo
  omega

theorem one_step (b : Nat) :
    (Upgrade 10000 (listKeys [11]) (listKeys [10]) b ↔ 4 ≤ b) ∧
    (Upgrade 10000 (listKeys [11]) (listKeys [12]) b ↔ 14 ≤ b) := by
  rw [migration (ks := [11]) (ls := [10]) (by decide) (by decide),
      migration (ks := [11]) (ls := [12]) (by decide) (by decide)]
  rw [charge (m := price [10] 10000 [11]) (b := 3) (by decide) (by decide),
      charge (m := price [12] 10000 [11]) (b := 13) (by decide) (by decide)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem fresh_neighbors :
    digits (measure 10000 [10]) = 112 ∧ digits (measure 10000 [12]) = 131 :=
  ⟨charge (b := 111) (by decide) (by decide),charge (b := 130) (by decide) (by decide)⟩

theorem late_change (b : Nat) :
    digits (measure 10000 [11]) = 121 ∧
    digits (measure 10000 cutoffs) = 121 ∧
    (Upgrade 10000 (listKeys [11]) (listKeys cutoffs) b ↔ 10 ≤ b) := by
  rw [migration (ks := [11]) (ls := cutoffs) (by decide) (by decide)]
  rw [charge (m := price cutoffs 10000 [11]) (b := 9) (by decide) (by decide)]
  exact ⟨charge (b := 120) (by decide) (by decide),charge (b := 120) (by decide) (by decide),Iff.rfl⟩

theorem reuse :
    price [9,3] 11 [6] = 20 ∧ price [9] 11 [6] = 20 ∧ price [3] 11 [6] = 20 := by decide

theorem long_wait (b t : Nat) :
    (Gap.Transfers 10000 (listKeys [11]) b t ↔ 9989 ≤ b+t) ∧
    ((∃ ks, ordered 10000 ks = true ∧ ks.length ≤ 11 ∧ Gap.Transfers 10000 (listKeys ks) b t)
      ↔ 833 ≤ b+t) :=
  ⟨Gap.time_storage (Gap.maximum (ks := [11]) (by decide)) b t,Gap.design 10000 11 b t⟩

end Delegation.Retool
