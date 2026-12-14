import Delegation.Numbering

/-!
One representative per observable equivalence class. Counting these
points proves termination of finite partition refinement and yields
a dense code that can be executed later.
-/
namespace Delegation.Classes
variable {S : Type}

structure Relation (S : Type) where
  link : S → S → Bool
  reflexive : ∀ x, link x x = true
  symmetric : ∀ {x y}, link x y = true → link y x = true
  transitive : ∀ {x y z}, link x y = true → link y z = true → link x z = true

variable (r : Relation S)

def reps : List S → List S
  | [] => []
  | x::xs => if xs.any (r.link x) then reps xs else x :: reps xs

theorem included (xs : List S) : (reps r xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    rw [reps]
    split
    · exact ih.cons _
    · exact ih.cons₂ _

theorem covers {xs : List S} {x : S} (mem : x ∈ xs) :
    ∃ z, z ∈ reps r xs ∧ r.link x z = true := by
  induction xs generalizing x with
  | nil => contradiction
  | cons y ys ih =>
    rw [reps]
    split
    · rename_i found
      rcases List.mem_cons.mp mem with rfl|rest
      · obtain ⟨z,m,h⟩ := List.any_eq_true.mp found
        obtain ⟨a,p,k⟩ := ih m
        exact ⟨a,p,r.transitive h k⟩
      · exact ih rest
    · rcases List.mem_cons.mp mem with rfl|rest
      · exact ⟨_,List.mem_cons_self,r.reflexive _⟩
      obtain ⟨z,m,h⟩ := ih rest
      exact ⟨z,List.mem_cons_of_mem _ m,h⟩

theorem separated (xs : List S) :
    (reps r xs).Pairwise (fun x y => r.link x y ≠ true) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [reps]
    split
    · exact ih
    · rename_i absent
      exact List.pairwise_cons.mpr ⟨fun y mem hit =>
        absent (List.any_eq_true.mpr ⟨y,(included _ _).subset mem,hit⟩),ih⟩

theorem unique {xs : List S} {x y : S}
    (rep : xs.Pairwise (fun a b => r.link a b ≠ true))
    (mx : x ∈ xs) (my : y ∈ xs) (eq : r.link x y = true) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp rep
    rcases List.mem_cons.mp mx with rfl|insideX <;> rcases List.mem_cons.mp my with rfl|insideY
    · rfl
    · exact (first _ insideY eq).elim
    · exact (first _ insideX (r.symmetric eq)).elim
    · exact ih rest insideX insideY

theorem refine {a b : Relation S} (narrow : ∀ u v, b.link u v = true → a.link u v = true)
    (xs : List S) : (reps a xs).Sublist (reps b xs) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    rw [reps,reps]
    split
    · split
      · exact ih
      · exact ih.cons _
    · rename_i old
      have no : xs.any (b.link x) ≠ true := by
        intro h
        obtain ⟨y,m,k⟩ := List.any_eq_true.mp h
        exact old (List.any_eq_true.mpr ⟨y,m,narrow x y k⟩)
      rw [if_neg no]
      exact ih.cons₂ _

/-- The refinement stops precisely when its number of classes stops
increasing. The argument does not assume the state list is unique. -/
theorem same_if_equal {a b : Relation S} (narrow : ∀ u v, b.link u v = true → a.link u v = true)
    {xs : List S} (all : ∀ x, x ∈ xs) (count : (reps a xs).length = (reps b xs).length) :
    a.link = b.link := by
  have eq := (refine narrow xs).eq_of_length count
  funext u v
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_,narrow u v⟩
  intro h
  obtain ⟨x,mx,ux⟩ := covers b (all u)
  obtain ⟨y,my,vy⟩ := covers b (all v)
  have ok := separated a xs
  rw [eq] at ok
  have e := unique a ok mx my (a.transitive (a.symmetric (narrow _ _ ux))
    (a.transitive h (narrow _ _ vy)))
  subst y
  exact b.transitive ux (b.symmetric vy)

/-- A compact label. A nonrepresented input would receive the
length of the list, which the coverage proof excludes. -/
def label (x : S) : List S → Nat
  | [] => 0
  | y::ys => if r.link x y then 0 else label x ys + 1

theorem found {xs : List S} {x y : S} (mem : y ∈ xs) (hit : r.link x y = true) :
    label r x xs < xs.length := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [label]
    split
    · exact Nat.zero_lt_succ _
    · rename_i no
      rcases List.mem_cons.mp mem with rfl|rest
      · contradiction
      · exact Nat.succ_lt_succ (ih rest)

theorem label_iff {xs : List S} {x y : S} (lt : label r x xs < xs.length) :
    label r x xs = label r y xs ↔ r.link x y = true := by
  induction xs with
  | nil => simp at lt
  | cons z zs ih =>
    rw [label,label]
    rw [label,List.length_cons] at lt
    by_cases h : r.link x z = true
    · rw [if_pos h]
      split
      · rename_i vy
        exact ⟨fun _ => r.transitive h (r.symmetric vy),fun _ => rfl⟩
      · rename_i no
        exact ⟨by omega,fun yes => (no (r.transitive (r.symmetric yes) h)).elim⟩
    rw [if_neg h] at lt ⊢
    split
    · rename_i vy
      exact ⟨by omega,fun yes => (h (r.transitive yes vy)).elim⟩
    · rw [Nat.succ.injEq,ih (by omega)]

theorem label_getD {xs : List S} {i : Nat} (lt : i < xs.length)
    (sep : xs.Pairwise (fun a b => r.link a b ≠ true)) (fallback : S) :
    label r (xs[i]?.getD fallback) xs = i := by
  induction xs generalizing i with
  | nil => simp at lt
  | cons y ys ih =>
    obtain ⟨absent,sub⟩ := List.pairwise_cons.mp sep
    cases i with
    | zero => simp [label,r.reflexive]
    | succ i =>
      have size : i < ys.length := Nat.lt_of_succ_lt_succ lt
      have mem : ys[i]?.getD fallback ∈ ys := by simp [List.getElem?_eq_getElem size]
      have no : r.link (ys[i]?.getD fallback) y ≠ true := fun eq => absent _ mem (r.symmetric eq)
      simp only [List.getElem?_cons_succ,label,if_neg no,ih size sub]

def numbering {E Y : Type} (t : Memory.Machine S E Y) (xs : List S) (fallback : S)
    (all : ∀ x, x ∈ xs) (correct : ∀ x y, r.link x y = true ↔ Memory.Equivalent t x y) :
    Memory.Numbering t (reps r xs).length where
  number x := label r x (reps r xs)
  repr i := (reps r xs)[i]?.getD fallback
  bound x := by
    obtain ⟨_,mem,hit⟩ := covers r (all x)
    exact found r mem hit
  onto _ lt := label_getD r lt (separated _ _) _
  same x y := by
    obtain ⟨_,mem,hit⟩ := covers r (all x)
    exact (label_iff r (found r mem hit)).trans (correct x y)

end Delegation.Classes
