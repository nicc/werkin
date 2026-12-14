import Std

/-!
A finite set of tests separating successive Boolean approximations
suffices for stabilization. The domain itself may be infinite. The
bound counts tests, so duplicate observations only weaken the bound.
-/
namespace Delegation.Iteration
variable {S : Type}

def Sub (x y : S → Bool) := ∀ s, x s = true → y s = true

theorem filtered {x y : S → Bool} (le : Sub x y) (xs : List S) :
    (xs.filter x).Sublist (xs.filter y) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons a xs ih =>
    rw [List.filter_cons,List.filter_cons]
    cases h : x a with
    | false =>
      cases y a
      · exact ih
      · exact ih.cons _
    | true => rw [le a h]; exact ih.cons₂ _

def Separates (xs : List S) (f : Nat → S → Bool) :=
  ∀ n, (∀ s, s ∈ xs → f n s = f (n+1) s) → f n = f (n+1)

theorem positive_step {xs : List S} {f : Nat → S → Bool} (sep : Separates xs f)
    (up : ∀ n, Sub (f n) (f (n+1))) {n : Nat} (diff : f n ≠ f (n+1)) :
    (xs.filter (f n)).length < (xs.filter (f (n+1))).length := by
  have inc := filtered (up n) xs
  by_cases e : (xs.filter (f n)).length = (xs.filter (f (n+1))).length
  · have eq := inc.eq_of_length e
    exfalso
    apply diff
    apply sep
    intro s mem
    have h : s ∈ xs.filter (f n) ↔ s ∈ xs.filter (f (n+1)) := by rw [eq]
    simpa [mem] using h
  · exact Nat.lt_of_le_of_ne inc.length_le e

theorem stabilize {xs : List S} {f : Nat → S → Bool} (sep : Separates xs f)
    (up : ∀ n, Sub (f n) (f (n+1)))
    (persist : ∀ n, f n = f (n+1) → f (n+1) = f (n+2)) :
    f xs.length = f (xs.length+1) := by
  have bound : ∀ n, f n ≠ f (n+1) → n+1 ≤ (xs.filter (f (n+1))).length := by
    intro n
    induction n with
    | zero =>
      intro d
      have := positive_step sep up d
      omega
    | succ n ih =>
      intro d
      have prev := ih (fun e => d (persist n e))
      have := positive_step sep up d
      omega
  by_cases same : f xs.length = f (xs.length+1)
  · exact same
  have := bound xs.length same
  have := List.length_filter_le (f (xs.length+1)) xs
  omega

theorem stabilize_down {xs : List S} {f : Nat → S → Bool} (sep : Separates xs f)
    (down : ∀ n, Sub (f (n+1)) (f n))
    (persist : ∀ n, f n = f (n+1) → f (n+1) = f (n+2)) :
    f xs.length = f (xs.length+1) := by
  let g := fun n s => !(f n s)
  have flip (i j : Nat) : g i = g j ↔ f i = f j := by
    constructor
    · intro h; funext s; simpa [g] using congrFun h s
    · intro h; funext s; simp [g,h]
  apply (flip _ _).mp
  refine stabilize (f := g) ?_ ?_ ?_
  · intro n same
    exact (flip _ _).mpr (sep n (fun s mem => by simpa [g] using same s mem))
  · intro n s now
    simp [g] at now ⊢
    cases k : f (n+1) s
    · rfl
    · exact (down n s k).symm.trans now
  · exact fun n eq => (flip _ _).mpr (persist n ((flip _ _).mp eq))

end Delegation.Iteration
