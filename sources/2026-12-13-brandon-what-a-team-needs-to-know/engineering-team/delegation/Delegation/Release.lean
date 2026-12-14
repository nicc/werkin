import Delegation.Envelope

/-!
Two linear scans of the service list certify a release decision.
No enumeration of request positions or joint traces is needed.
-/
namespace Delegation.Window

/-- Is there enough capacity for one more bad request than the budget?
Use the dual threshold to test if the good requests could also fit. -/
def fast (n k z : Nat) (bs : List Nat) : Verdict :=
  if n ≤ z ∨ credits (z+1) bs < k*(z+1) then .pass
  else if credits (n-z) (tokens n bs) < (bs.length+1-k)*(n-z) then .fail
  else .align

theorem fast_eq (n k z : Nat) (bs : List Nat) : fast n k z bs = verdict n k z bs := by
  have high := upper_iff n k (z+1) bs
  have low := upper_iff n (bs.length+1-k) (n-z) (tokens n bs)
  have pos : upper n k bs ≤ z ↔ n ≤ z ∨ credits (z+1) bs < k*(z+1) := by omega
  have neg : z < lower n k bs ↔
      credits (n-z) (tokens n bs) < (bs.length+1-k)*(n-z) := by
    unfold lower
    omega
  unfold fast verdict
  simp only [pos,neg]

theorem fast_align {n : Nat} {bs : List Nat} (valid : Valid n bs) (k z : Nat) :
    fast n k z bs = .align ↔ Ambiguous n k z bs := by
  rw [fast_eq,align_iff valid]

/-- A solver returning two contradictory matrices at exactly the
decision boundary whenever the aggregate counts are insufficient. -/
def showConflict (n k z : Nat) (bs : List Nat) : Option (List Row × List Row) :=
  if fast n k z bs = .align then
    some (build n z bs 0 0,build n (z+1) bs 0 0)
  else none

theorem showConflict_correct {n k z : Nat} {bs : List Nat} (valid : Valid n bs)
    {x y : List Row} (out : showConflict n k z bs = some (x,y)) :
    margins n x = bs ∧ margins n y = bs ∧ misses n k x = z ∧ misses n k y = z+1 := by
  unfold showConflict at out
  split at out
  · rename_i yes
    rw [fast_eq] at yes
    have pair := knife_edge valid yes
    have a := construct valid ((exact _ _ _ _).mp pair.1).2
    have b := construct valid ((exact _ _ _ _).mp pair.2).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj out)
    exact ⟨a.1,b.1,a.2,b.2⟩
  · contradiction

theorem showConflict_complete {n : Nat} {bs : List Nat} (valid : Valid n bs) (k z : Nat) :
    (∃ x y, showConflict n k z bs = some (x,y)) ↔ Ambiguous n k z bs := by
  rw [← fast_align valid]
  unfold showConflict
  split <;> simp_all

theorem upper_at {n k v : Nat} {bs : List Nat} (le : v ≤ n) (yes : k*v ≤ credits v bs)
    (no : n ≤ v ∨ credits (v+1) bs < k*(v+1)) : upper n k bs = v := by
  have l := (upper_iff n k v bs).mpr ⟨le,yes⟩
  have u := upper_iff n k (v+1) bs
  omega

theorem lower_at {n k v : Nat} {bs : List Nat} (le : v ≤ n)
    (yes : (bs.length+1-k)*(n-v) ≤ credits (n-v) (tokens n bs))
    (no : v = 0 ∨ credits (n-v+1) (tokens n bs) < (bs.length+1-k)*(n-v+1)) :
    lower n k bs = v := by
  unfold lower
  rw [upper_at (Nat.sub_le n v) yes (by omega)]
  omega

theorem five_components :
    lower 10000 1 [100,100,100,100,100] = 100 ∧
    upper 10000 1 [100,100,100,100,100] = 500 ∧
    fast 10000 1 150 [100,100,100,100,100] = .align ∧
    fast 10000 1 99 [100,100,100,100,100] = .fail ∧
    fast 10000 1 500 [100,100,100,100,100] = .pass := by
  refine ⟨lower_at ?_ ?_ ?_,upper_at ?_ ?_ ?_,?_⟩ <;> decide

/-- 3 of 5 misses. A single unreliable component cannot force a
quorum failure by itself, even though its count dominates the sum. -/
theorem skew :
    lower 10000 3 [9000,40,30,20,10] = 0 ∧
    upper 10000 3 [9000,40,30,20,10] = 50 ∧
    fast 10000 3 50 [9000,40,30,20,10] = .pass ∧
    fast 10000 3 49 [9000,40,30,20,10] = .align := by
  refine ⟨lower_at ?_ ?_ ?_,upper_at ?_ ?_ ?_,?_⟩ <;> decide

end Delegation.Window
