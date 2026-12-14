import Delegation.Counting

/-!
Finite signed measures. A nonzero total has a nonzero cell for any
equivalence relation, even when there is no given enumeration of cells.
-/
namespace Delegation.Signed

variable {X : Type} {xs : List X}

def mass (w : X → Int) : List X → Int
  | [] => 0
  | x::xs => w x + mass w xs

theorem congr {w v : X → Int} (h : ∀ x, x ∈ xs → w x = v x) :
    mass w xs = mass v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mass,mass,h _ List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

theorem zero {w : X → Int} (h : ∀ x, x ∈ xs → w x = 0) : mass w xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mass,h _ List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]
    rfl

theorem nonzero {w : X → Int} (ne : mass w xs ≠ 0) : ∃ x, x ∈ xs ∧ w x ≠ 0 := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply zero
  intro x m
  exact Classical.byContradiction (fun h => no ⟨x,m,h⟩)

theorem split (w : X → Int) (xs : List X) (f : X → Bool) :
    mass w (xs.filter f) + mass w (xs.filter (fun x => !f x)) = mass w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [List.filter_cons,h,mass] <;> omega

def mask (w : X → Int) (f : X → Bool) (x : X) := if f x then w x else 0

theorem restrict (w : X → Int) (xs : List X) (f : X → Bool) :
    mass w (xs.filter f) = mass (mask w f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [List.filter_cons,h,mass,mask,ih]

theorem shrinking {f : X → Bool} {x : X} (m : x ∈ xs) (v : f x = false) :
    (xs.filter f).length < xs.length := by
  have hit : x ∈ xs.filter fun y => !f y := List.mem_filter.mpr ⟨m,by simp [v]⟩
  have := List.length_pos_of_mem hit
  have := Counting.split_length f xs
  omega

theorem strip {f g : X → Bool} (imp : ∀ x, x ∈ xs → g x = true → f x = true) :
    (xs.filter f).filter g = xs.filter g := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x m
  cases h : g x
  · simp
  · simp [imp x m h]

structure Classes (X : Type) where
  same : X → X → Bool
  self : ∀ x, same x x = true
  rev : ∀ x y, same x y = true → same y x = true
  cat : ∀ x y z, same x y = true → same y z = true → same x z = true

variable (c : Classes X) (w : X → Int)

theorem some_cell {xs : List X} (ne : mass w xs ≠ 0) :
    ∃ x, x ∈ xs ∧ mass w (xs.filter (c.same x)) ≠ 0 := by
  obtain ⟨u,m,_⟩ := nonzero ne
  by_cases ok : mass w (xs.filter (c.same u)) ≠ 0
  · exact ⟨u,m,ok⟩
  let rest := fun x => !c.same u x
  have smaller : (xs.filter rest).length < xs.length := shrinking m (by simp [rest,c.self])
  have total : mass w (xs.filter rest) ≠ 0 := by
    have eq := split w xs (c.same u)
    unfold rest
    omega
  obtain ⟨x,h,part⟩ := some_cell total
  obtain ⟨inside,n⟩ := List.mem_filter.mp h
  refine ⟨x,inside,?_⟩
  rw [strip] at part
  · exact part
  intro y _ yes
  have no : c.same u y ≠ true := by
    intro e
    have := c.cat u y x e (c.rev x y yes)
    simp [rest,this] at n
  simp [rest,no]
termination_by xs.length
decreasing_by exact smaller

theorem another {z : X} (a : mass w (xs.filter (c.same z)) ≠ 0) (zeroed : mass w xs = 0) :
    ∃ x, x ∈ xs ∧ c.same z x = false ∧ mass w (xs.filter (c.same x)) ≠ 0 := by
  let rest := fun x => !c.same z x
  have total : mass w (xs.filter rest) ≠ 0 := by
    have eq := split w xs (c.same z)
    unfold rest
    omega
  obtain ⟨x,h,part⟩ := some_cell c w total
  obtain ⟨inside,n⟩ := List.mem_filter.mp h
  refine ⟨x,inside,by simpa [rest] using n,?_⟩
  rw [strip] at part
  · exact part
  intro y _ yes
  have no : c.same z y ≠ true := by
    intro e
    have := c.cat z y x e (c.rev x y yes)
    simp [rest,this] at n
  simp [rest,no]

end Delegation.Signed
