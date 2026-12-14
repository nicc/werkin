import Delegation.Equalize

/-!
A matching team can sequence batches of preassigned workers. Each
worker reports just one bit. After the first batch with a red light,
later rounds are silent.
-/
namespace Delegation.First

variable {I : Type} (s : Staff I) (n : Nat)

def red (i : I) (x : Run) :=
  (List.range n).any fun j => s.view i j && x j

def fired (g : List I) (x : Run) := g.any (fun i => red s n i x)
def reset (g : List I) (x : Run) := if fired s n g x then ok else x

def Covers (is : List I) :=
  is ⊆ s.people ∧ ∀ j, j < n → ∃ i, i ∈ is ∧ s.view i j = true

variable {s n} {i : I} {x y : Run} {g : List I} {gs : List (List I)}

theorem reports : red s n i x = true ↔
    ∃ j, j < n ∧ s.view i j = true ∧ x j = true := by
  simp [red]

theorem same_red (h : Sees (s.view i) x y) : red s n i x = red s n i y := by
  rw [Bool.eq_iff_iff,reports,reports]
  constructor
  · rintro ⟨j,l,a,b⟩; exact ⟨j,l,a,(h j a).symm.trans b⟩
  · rintro ⟨j,l,a,b⟩; exact ⟨j,l,a,(h j a).trans b⟩

theorem clean (s : Staff I) (n : Nat) (i : I) : red s n i ok = false := by
  cases h : red s n i ok
  · rfl
  · obtain ⟨j,_,_,e⟩ := reports.mp h
    contradiction

theorem green (h : Covers s n gs.flatten) :
    binary n x = true ↔ ∀ i, i ∈ gs.flatten → red s n i x = false := by
  simp only [binary,beq_iff_eq,none_iff]
  constructor
  · intro clear i _
    cases e : red s n i x
    · rfl
    · obtain ⟨j,l,_,v⟩ := reports.mp e
      simp [clear j l] at v
  · intro pass j lt
    obtain ⟨i,m,v⟩ := h.2 _ lt
    cases e : x j
    · rfl
    · have a := (reports (s := s) (n := n) (x := x) (i := i)).mpr ⟨j,lt,v,e⟩
      simp [pass i m] at a

variable [DecidableEq I]

def poll (s : Staff I) (n : Nat) : List (List I) → Protocol I Bool
  | [] => fun _ _ _ => false
  | g::gs => fun r i x => match r with
    | 0 => decide (i ∈ g) && red s n i x
    | t+1 => poll s n gs t i (reset s n g x)

theorem split_record {t : Nat} (roster : g ⊆ s.people) :
    Same s (poll s n (g::gs)) (t+1) x y ↔
      (∀ i, i ∈ g → red s n i x = red s n i y) ∧
      Same s (poll s n gs) t (reset s n g x) (reset s n g y) := by
  constructor
  · intro h
    exact ⟨fun i m => by simpa [poll,m] using h 0 (Nat.zero_lt_succ _) i (roster m),
      fun j a i m => h (j+1) (Nat.succ_lt_succ a) _ m⟩
  · rintro ⟨a,b⟩ r l i m
    cases r with
    | zero => by_cases h : i ∈ g <;> simp [poll,h,show i ∈ g → red s n i x = red s n i y from a i]
    | succ r => exact b r (Nat.lt_of_succ_lt_succ l) _ m

omit [DecidableEq I] in
theorem public (h : ∀ i, i ∈ g → red s n i x = red s n i y) :
    fired s n g x = fired s n g y := by
  rw [Bool.eq_iff_iff,fired,fired,List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨i,m,e⟩; exact ⟨i,m,(h i m).symm.trans e⟩
  · rintro ⟨i,m,e⟩; exact ⟨i,m,(h i m).trans e⟩

theorem lawful (n : Nat) (roster : gs.flatten ⊆ s.people) :
    Local s (poll s n gs) gs.length := by
  induction gs with
  | nil => exact fun _ l => (Nat.not_lt_zero _ l).elim
  | cons g gs ih =>
    have a : g ⊆ s.people := fun _ m => roster (List.mem_append.mpr (.inl m))
    have b : gs.flatten ⊆ s.people := fun _ m => roster (List.mem_append.mpr (.inr m))
    intro t lt i m x y sees old
    cases t with
    | zero => simp [poll,same_red (n := n) sees]
    | succ t =>
      have h := (split_record a).mp old
      have eq : Sees (s.view i) (reset s n g x) (reset s n g y) := by
        rw [reset,reset,public h.1]
        split
        · exact fun _ _ => rfl
        · exact sees
      exact ih b _ (Nat.lt_of_succ_lt_succ lt) i m _ _ eq h.2

theorem pass_forward (roster : gs.flatten ⊆ s.people)
    (eq : Same s (poll s n gs) gs.length x y)
    (pass : ∀ i, i ∈ gs.flatten → red s n i x = false) :
    ∀ i, i ∈ gs.flatten → red s n i y = false := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have a : g ⊆ s.people := fun _ m => roster (List.mem_append.mpr (.inl m))
    have b : gs.flatten ⊆ s.people := fun _ m => roster (List.mem_append.mpr (.inr m))
    obtain ⟨front,rest⟩ := (split_record a).mp eq
    intro i m
    rcases List.mem_append.mp m with m|m
    · exact (front i m).symm.trans (pass _ (List.mem_append.mpr (.inl m)))
    · have no : fired s n g x = false := by
        apply List.any_eq_false.mpr
        intro k u
        exact Bool.false_ne_true ∘ (Eq.trans (pass k (List.mem_append.mpr (.inl u))).symm)
      simp only [reset,← public front,no,if_false,Bool.false_eq_true] at rest
      exact ih b rest (fun _ l => pass _ (List.mem_append.mpr (.inr l))) i m

theorem correct (h : Covers s n gs.flatten) :
    Verdict s (poll s n gs) gs.length n := by
  intro x y eq
  rw [Bool.eq_iff_iff,green h,green h]
  exact ⟨pass_forward h.1 eq,pass_forward h.1 (sym eq)⟩

end Delegation.First
