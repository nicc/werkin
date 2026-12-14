import Delegation.Tolerance

namespace Delegation.Interaction
open Fingerprint

theorem approximation_lower {n k t : Nat} {p : Test (n+1)}
    (nonzero : contrast (n+1) p ≠ 0) (f : Hist (n+1))
    (ok : Approx (publish _ f) p t k) : width n (publish _ f) ≤ 2^k * block p t := by
  obtain ⟨enc,dec,ok⟩ := ok
  apply Nat.le_of_not_lt
  intro tooSmall
  let ds := publish (n+1) f
  let b := block p t
  let z := fun i : Fin (2^k+1) => low n ds + i.val*b
  let row := fun i => rebuild (n+1) ds (z i)
  have valid (i : Fin (2^k+1)) :
      publish (n+1) (row i) = ds ∧ row i (zero (n+1)) = z i := by
    have left := contains n f
    have order : low n ds ≤ high n ds := Nat.le_trans left.1 left.2
    have le : i.val*b ≤ 2^k*b := Nat.mul_le_mul_right b (Nat.le_of_lt_succ i.isLt)
    change 2^k*b < high n ds - low n ds + 1 at tooSmall
    have fit : low n ds ≤ z i ∧ z i ≤ high n ds := by unfold z; omega
    have claim := realized f ((range_iff n f _).mpr fit)
    exact ⟨published.mpr claim.1,claim.2⟩
  let emit := fun i => enc (row i)
  have unique : (List.finRange (2^k+1)).Pairwise (fun i j => emit i ≠ emit j) := by
    apply (Counting.distinct_fin _).imp
    intro i j ne
    apply must_split nonzero ok (valid i).1 (valid j).1
    rw [(valid i).2,(valid j).2]
    have different : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    change b ≤ _
    unfold z
    rcases Nat.lt_or_gt_of_ne different with lt|gt
    · have h : (i.val+1)*b ≤ j.val*b := Nat.mul_le_mul_right b lt
      rw [Nat.succ_mul] at h
      omega
    · have h : (j.val+1)*b ≤ i.val*b := Nat.mul_le_mul_right b gt
      rw [Nat.succ_mul] at h
      omega
  have bad := Bits.injection_bound emit unique
  rw [List.length_finRange] at bad
  omega

/-- Exact bounded-error communication frontier for each observed deck.
At zero error and nonzero contrast, a tally costs a whole joint table. -/
theorem precision_iff (n k t : Nat) (f : Hist (n+1)) (p : Test (n+1)) :
    Approx (publish (n+1) f) p t k ↔
      contrast (n+1) p = 0 ∨ width n (publish (n+1) f) ≤ 2^k * block p t := by
  constructor
  · intro ok
    by_cases eq : contrast (n+1) p = 0
    · exact Or.inl eq
    · exact Or.inr (approximation_lower eq f ok)
  · rintro (eq|room)
    · refine ⟨fun _ => zero k,fun _ => tally _ p f,?_⟩
      intro g same
      have claim := response (forced (published.mp same)) p
      rw [eq,Int.mul_zero] at claim
      dsimp only [Fits]
      omega
    · exact ⟨_,_,display_ok room⟩

theorem fiber_width (n H : Nat) :
    width n (publish (n+1) (fiber n H 0)) = H/2^n+1 := by
  have lo : 0 ≤ H/2^n := Nat.zero_le _
  have hi : H/2^n ≤ H/2^n := Nat.le_refl _
  let x := fiber n H 0
  let y := fiber n H (H/2^n)
  have max := possible_width n x
  rw [fiber_size lo] at max
  have delta := fiber_diff hi lo (zero _)
  rw [alt_origin] at delta
  have eq := published.mpr (invisible (fiber_diff hi lo))
  have l := contains n x
  have u := contains n y
  rw [eq] at u
  unfold x y width at *
  omega

theorem uniform_precision (n k t H : Nat) (p : Test (n+1)) :
    (∀ f, sum (n+1) f = H → Approx (publish (n+1) f) p t k) ↔
    contrast (n+1) p = 0 ∨ H/2^n+1 ≤ 2^k * block p t := by
  constructor
  · intro any
    have h := any (fiber n H 0) (fiber_size (Nat.zero_le _))
    rwa [precision_iff,fiber_width] at h
  · intro h f size
    rw [precision_iff]
    have le := possible_width n f
    rw [size] at le
    exact h.imp_right (Nat.le_trans le)

theorem majority_budgets :
    (∀ f, sum 3 f = 10000 → Approx (publish 3 f) (vote 3 2) 0 12) ∧
    ¬ (∀ f, sum 3 f = 10000 → Approx (publish 3 f) (vote 3 2) 0 11) ∧
    (∀ f, sum 3 f = 10000 → Approx (publish 3 f) (vote 3 2) 100 5) ∧
    ¬ (∀ f, sum 3 f = 10000 → Approx (publish 3 f) (vote 3 2) 100 4) := by
  simp only [uniform_precision]
  decide

end Delegation.Interaction
