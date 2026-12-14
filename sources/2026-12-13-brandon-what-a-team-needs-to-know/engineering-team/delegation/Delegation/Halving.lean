import Delegation.Parity

/-! Deterministically find a binary parity row that eliminates strictly
more than half of a finite, nonempty list of nonzero differences. -/
namespace Delegation.Fingerprint

def left (n : Nat) (xs : List (Bits (n+1))) : List (Bits n) :=
  xs.filterMap (fun a => if (a : Bool × Bits n).1 then none else some (a : Bool × Bits n).2)

def remaining (n : Nat) (m : Bits n) (xs : List (Bits n)) :=
  xs.filter fun x => !dot n m x

def missesOne (n : Nat) (m : Bits n) (xs : List (Bits n)) :=
  (remaining n m xs).length

theorem still {n : Nat} {m x : Bits n} {xs : List (Bits n)} :
    x ∈ remaining n m xs ↔ x ∈ xs ∧ dot n m x = false := by
  simp [remaining]

theorem clean_left {n : Nat} {xs : List (Bits (n+1))} (h : Clean (n+1) xs) :
    Clean n (left n xs) := by
  intro x mem
  obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp mem
  change Bool × Bits n at a
  obtain ⟨b,t⟩ := a
  cases b
  · simp at eq
    intro ez
    exact h _ ha (congrArg (fun z => (false,z)) (eq.trans ez))
  · simp at eq

theorem clean_remaining {n : Nat} {xs : List (Bits n)} (h : Clean n xs) (m : Bits n) :
    Clean n (remaining n m xs) := by
  exact fun x hx => h x (still.mp hx).1

/-- On a leading one, exactly one head-bit choice misses. On a leading
zero, both miss or both hit according to the tail. -/
theorem split_misses (n : Nat) (m : Bits n) (xs : List (Bits (n+1))) :
    missesOne (n+1) (false,m) xs + missesOne (n+1) (true,m) xs + (left n xs).length =
    2 * missesOne n m (left n xs) + xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change Bool × Bits n at a
    obtain ⟨b,x⟩ := a
    cases b <;> cases e : dot n m x <;>
      simp [missesOne,remaining,dot,e,left,List.filter_cons] at ih ⊢ <;> omega

theorem leading_only (n : Nat) (xs : List (Bits (n+1))) (h : left n xs = []) :
    missesOne (n+1) (true,zero n) xs = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro a mem
  change Bool × Bits n at a
  obtain ⟨b,x⟩ := a
  cases b
  · have present : x ∈ left n xs := List.mem_filterMap.mpr ⟨(false,x),mem,rfl⟩
    simp [h] at present
  · simp [dot,dot_zero]

/-- Recurse only on the differences starting with zero. Then choose the
better of the two extensions. If every difference starts with one the
first coordinate alone detects all of them. -/
def row : (n : Nat) → List (Bits n) → Bits n
  | 0, _ => ()
  | n+1, xs =>
    let rest := left n xs
    if rest.isEmpty then (true,zero n)
    else
      let m := row n rest
      if missesOne (n+1) (false,m) xs ≤ missesOne (n+1) (true,m) xs
      then (false,m) else (true,m)

theorem strict_halving (n : Nat) (xs : List (Bits n))
    (clean : Clean n xs) (ne : xs ≠ []) :
    2 * missesOne n (row n xs) xs < xs.length := by
  induction n with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact (clean x List.mem_cons_self (Subsingleton.elim (α := Unit) _ _)).elim
  | succ n ih =>
    rw [row]
    by_cases h : left n xs = []
    · simp only [h,List.isEmpty_nil,if_true,leading_only n xs h]
      have pos : xs.length ≠ 0 := fun hz => ne (List.length_eq_zero_iff.mp hz)
      omega
    · have sub := ih (left n xs) (clean_left clean) h
      have both := split_misses n (row n (left n xs)) xs
      have e : (left n xs).isEmpty = false := by simp [h]
      simp only [e,Bool.false_eq_true,if_false]
      split <;> omega

/-- Recursively target only the surviving blind spots. This constructs
actual rows rather than exhaustively searching 2^(n*k) matrices. -/
def pack (n : Nat) : (k : Nat) → List (Bits n) → Rows n k
  | 0, _ => ()
  | k+1, xs =>
    let m := row n xs
    (m,pack n k (remaining n m xs))

theorem pack_detects (n k : Nat) (xs : List (Bits n)) (clean : Clean n xs)
    (small : xs.length + 1 < 2^(k+1)) :
    ∀ x, x ∈ xs → sketch n k (pack n k xs) x ≠ zero k := by
  induction k generalizing xs with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by simp at small; omega)
    simp [empty]
  | succ k ih =>
    intro x mem eq
    let m := row n xs
    let rest := remaining n m xs
    have nonempty : xs ≠ [] := by intro e; simp [e] at mem
    have cut : 2 * rest.length < xs.length := strict_halving n xs clean nonempty
    have smaller : rest.length + 1 < 2^(k+1) := by
      rw [Nat.pow_succ _ (k+1)] at small
      omega
    change ((dot n m x,sketch n k (pack n k rest) x) : Bool × Bits k) = (false,zero k) at eq
    obtain ⟨hd,tl⟩ := Prod.mk.inj eq
    exact ih rest (clean_remaining clean m) smaller x (still.mpr ⟨mem,hd⟩) tl

/-- For k bits of output, every list of at most 2^(k+1)-2 required pairs
can be preserved by a computed linear report, at any input width. -/
theorem pack_suite (n k : Nat) (suite : List (Bits n × Bits n))
    (diff : ∀ p, p ∈ suite → p.1 ≠ p.2) (small : suite.length + 1 < 2^(k+1)) :
    ∀ p, p ∈ suite →
      sketch n k (pack n k (differences n suite)) p.1 ≠
      sketch n k (pack n k (differences n suite)) p.2 := by
  intro p hp eq
  have size : (differences n suite).length + 1 < 2^(k+1) := by simpa [differences] using small
  exact pack_detects n k _ (clean_differences n suite diff) size _
    (List.mem_map.mpr ⟨p,hp,rfl⟩) ((sketch_delta n k _ p.1 p.2).mpr eq)

end Delegation.Fingerprint
