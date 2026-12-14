import Delegation.ReuseCost

/-! At *every* deadline the optimal symmetric decision protocol can
be arranged to determine all future verdicts, if future records may be
stored in a different representation. This is weaker than exact refresh. -/
namespace Delegation.Symmetric
open First Thresholds Memory

variable {A M : Type} {n b c d : Nat} {K : Keys} {xs : List Nat} {x y : Run} {f : Nat → A}

def indexed (xs : List Nat) (x : Run) : Run := fun i => xs[i]?.elim false x

def Preserves (xs : List Nat) (K : Keys) (x y : Run) :=
  Agree xs.length K xs.length (indexed xs x) (indexed xs y)

theorem skipped (off : active xs.length K = false) : Preserves xs K x y :=
  transcript.mpr (irrelevant (Bool.eq_false_iff.mp off) _ _)

theorem restore_read (left : On (xs.take b) x y)
    (right : Preserves (xs.drop b) (after (xs.take b) K x) x y) :
    Preserves xs K x y := by
  induction b generalizing xs K with
  | zero => simpa [after] using right
  | succ b ih =>
    cases xs with
    | nil => exact skipped rfl
    | cons i xs =>
      cases h : active (i::xs).length K
      · exact skipped h
      rw [Preserves,List.length_cons,split h]
      have a : x i = y i := left i (by simp)
      refine ⟨a,?_⟩
      have off (z : Run) : tail (indexed (i::xs) z) = indexed xs z := by
        funext j; simp [tail,indexed]
      rw [off,off]
      apply ih
      · exact fun j m => left j (by simp [m])
      · exact right

theorem preserves (d : Nat) (inside : xs ⊆ List.range n) (ok : Ready d xs K)
    (same : Same (individuals n) (operate d xs K) d x y) : Preserves xs K x y := by
  induction d generalizing xs K with
  | zero => exact skipped (ok rfl)
  | succ d ih =>
    let b := width (d+1) xs.length K
    have eq : b = width (d+1) xs.length K := rfl
    have sub := List.Subset.trans (List.drop_sublist b xs).subset inside
    exact restore_read (first_replies inside eq same)
      (ih sub (remaining eq x) (rest_replies inside eq same))

theorem snapshot (h : Renewal.Before n x y) : snap n x = snap n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [snap,snap,h 0 (by omega)]
    exact congrArg (Prod.mk _) (ih (fun i l => h (i+1) (by omega)))

theorem restore_range (x : Run) (n : Nat) : snap n (indexed (List.range n) x) = snap n x := by
  apply snapshot
  intro i l
  simp [indexed,List.getElem?_eq_getElem (by simp [l] : i < (List.range n).length)]

def Maintains (p : Protocol Nat M) (n d : Nat) (f : Nat → A) :=
  ∀ x y, Same (individuals n) p d x y →
    Equivalent (meter n f) (snap n x) (snap n y)

def Later (n : Nat) (f : Nat → A) (d c : Nat) :=
  ∃ (M : Type) (p : Protocol Nat M), Local (individuals n) p d ∧
    Maintains p n d f ∧ Limit (individuals n) p d c

theorem seed_stream (pos : 0 < d) (e : Changes f K) :
    Maintains (operate d (List.range n) K) n d f := by
  intro x y h
  have a := preserves d (fun _ h => h) (fun z => (Nat.ne_of_gt pos z).elim) h
  rw [Preserves,List.length_range] at a
  rw [history,coincidence e,← restore_range x n,← restore_range y n]
  exact transcript.mp a

theorem no_premium (n : Nat) (f : Nat → A) (pos : 0 < d) (c : Nat) :
    Later n f d c ↔ Within n f d c := by
  classical
  constructor
  · rintro ⟨M,p,loc,h,lim⟩
    refine ⟨M,p,loc,?_,lim⟩
    intro x y eq
    rw [← count,← count n y]
    exact today _ (h x y eq)
  · intro ok
    have le := (optimal (exact_cuts f) n pos).mp ok
    refine ⟨Bool,_,protocol _ (fun _ h => h) _,seed_stream pos (exact_cuts f),?_⟩
    intro ys diff
    have b := price_ok _ _ _ _ _ diff
    rw [List.length_range] at b
    exact Nat.le_trans b le

end Delegation.Symmetric
