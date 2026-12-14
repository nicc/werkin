import Delegation.Storage

/-!
A range of r unmonitored consecutive counts hides r arbitrary old
observations. Conversely, the absence of such a range determines a
prefix of the most recent events. Window bits are newest first.
-/
namespace Delegation.Gap
open Thresholds Rolling

def Hole (n : Nat) (K : Keys) (r : Nat) :=
  ∃ p, p+r ≤ n ∧ ∀ i, p < i → i ≤ p+r → K i = false

def Largest (n : Nat) (K : Keys) (r : Nat) := Hole n K r ∧ ¬ Hole n K (r+1)

variable {n r h : Nat} {K : Keys}

theorem zero (n : Nat) (K : Keys) : Hole n K 0 := ⟨0,by omega,by intro; omega⟩

theorem length_bound (hole : Hole n K r) : r ≤ n := by
  obtain ⟨p,le,_⟩ := hole
  omega

theorem shorter (hole : Hole n K r) (le : h ≤ r) : Hole n K h := by
  obtain ⟨p,hi,off⟩ := hole
  exact ⟨p,by omega,fun i l _ => off i l (by omega)⟩

theorem lift (hole : Hole n K r) : Hole (n+1) K r := by
  obtain ⟨p,hi,off⟩ := hole
  exact ⟨p,by omega,off⟩

theorem lift_lower (hole : Hole n (lower K) r) : Hole (n+1) K r := by
  obtain ⟨p,hi,off⟩ := hole
  refine ⟨p+1,by omega,?_⟩
  rintro (_|i) l u
  · omega
  · exact off i (by omega) (by omega)

theorem inactive (whole : Hole n K n) : active n K ≠ true := by
  obtain ⟨p,hi,off⟩ := whole
  intro hit
  obtain ⟨i,lo,le,h⟩ := active_iff.mp hit
  rw [off i (by omega) (by omega)] at h
  contradiction

theorem live (small : ¬ Hole n K (h+1)) (long : h < n) : active n K = true := by
  apply Classical.byContradiction
  intro off
  apply small
  refine ⟨0,by omega,?_⟩
  intro i pos high
  exact Bool.eq_false_iff.mpr (fun hit => off (active_iff.mpr ⟨i,pos,by omega,hit⟩))

theorem determined (no : ¬ Hole n K (h+1)) {x y : Bits n}
    (same : SameFor n K x y) (i : Nat) (recent : i+h < n) :
    Bits.peek n x i = Bits.peek n y i := by
  induction n generalizing K i with
  | zero => omega
  | succ n ih =>
    change Bool × Bits n at x y
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    have eq := head (live no (by omega)) same
    subst b
    cases i with
    | zero => rfl
    | succ i =>
      cases a
      · exact ih (fun hole => no (lift hole)) (negative.mp same) i (by omega)
      · exact ih (fun hole => no (lift_lower hole)) (positive.mp same) i (by omega)

/-- A single observational class contains every possible r-bit ending
under a common newer prefix. The caller can choose the ending freely. -/
theorem hidden (hole : Hole n K r) :
    ∃ f : Bits r → Bits n, (∀ x y, SameFor n K (f x) (f y)) ∧
      ∀ x i, i < r → Bits.peek n (f x) (n-r+i) = Bits.peek r x i := by
  induction n generalizing K with
  | zero =>
    have : r = 0 := Nat.eq_zero_of_le_zero (length_bound hole)
    subst r
    exact ⟨id,irrelevant (inactive hole),fun _ i _ => by omega⟩
  | succ n ih =>
    by_cases whole : r = n+1
    · subst r
      exact ⟨id,irrelevant (inactive hole),fun _ i _ => by simp⟩
    have le := length_bound hole
    have offset (i : Nat) : n+1-r+i = (n-r+i)+1 := by omega
    obtain ⟨_|p,hi,off⟩ := hole
    · obtain ⟨f,same,peek⟩ := ih (K := K) ⟨0,by omega,off⟩
      refine ⟨fun x => (false,f x),fun x y => negative.mpr (same x y),?_⟩
      intro x i lt
      rw [offset,Bits.peek,peek _ _ lt]
    · have small : Hole n (lower K) r :=
        ⟨p,by omega,fun i lt upper => off (i+1) (by omega) (by omega)⟩
      obtain ⟨f,same,peek⟩ := ih small
      refine ⟨fun x => (true,f x),fun x y => positive.mpr (same x y),?_⟩
      intro x i lt
      rw [offset,Bits.peek,peek _ _ lt]

end Delegation.Gap
