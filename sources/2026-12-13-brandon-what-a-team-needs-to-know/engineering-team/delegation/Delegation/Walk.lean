import Delegation.Segments

/-! Any deadline and unbounded discussion. The all-pass branch fixes
a shortest schedule. A failed schedule returns a completely unseen flag. -/
namespace Delegation.First

variable {I : Type} (s : Staff I) (n : Nat)

def Seen := ∀ j, j < n → ∃ i, i ∈ s.people ∧ s.view i j = true

theorem moved {k : Nat} (lt : k < n) (h : ∃ i, i ∈ s.people ∧ s.view i k = true) :
    k < reach s n k := by
  obtain ⟨i,m,e⟩ := h
  refine step_bound m ?_ lt
  intro j l r
  rwa [show j = k by omega]

theorem stalled {k : Nat} (lt : k < n) (h : reach s n k = k) :
    ∀ i, i ∈ s.people → s.view i k = false := by
  intro i m
  cases a : s.view i k
  · rfl
  · have l := moved s n lt ⟨i,m,a⟩
    omega

theorem every {k : Nat} (h : Seen s n) (le : k ≤ n) :
    k ≤ through s n k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have a := moved s n le (h k le)
    exact Nat.le_trans a (mono s n (ih (by omega)))

theorem behind {j t : Nat} (h : j < through s n t) :
    ∃ i, i ∈ s.people ∧ s.view i j = true := by
  induction t with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ t ih =>
    by_cases l : j < through s n t
    · exact ih l
    · obtain ⟨i,m,e⟩ := best s n (through s n t)
        (Nat.lt_of_le_of_lt (Nat.le_of_not_gt l) h)
      exact ⟨i,m,span_covers _ _ _ _ (Nat.le_of_not_gt l) (by rw [e]; exact h)⟩

theorem eventually :
    (∃ t, Feasible s n t) ↔ Seen s n := by
  constructor
  · rintro ⟨t,h⟩ j lt
    exact behind s n (t := t) (by rwa [(decide_rounds _ _ _).mp h])
  · intro h
    exact ⟨n,(decide_rounds _ _ _).mpr
      (Nat.le_antisymm (within _ _ _) (every s n h (Nat.le_refl _)))⟩

theorem more {a b : Nat} (h : a ≤ b) : through s n a ≤ through s n b := by
  induction b with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ b ih =>
    by_cases l : a ≤ b
    · exact Nat.le_trans (ih l) (advance _ _ _)
    · simp [show a = b+1 by omega]

theorem shortest {d : Nat} (done : through s n d = n)
    (strict : ∀ t, t < d → through s n t < n) (t : Nat) :
    Feasible s n t ↔ d ≤ t := by
  unfold Feasible
  rw [decide_rounds]
  constructor
  · intro eq
    by_cases l : t < d
    · have := strict _ l
      omega
    · omega
  · intro le
    exact Nat.le_antisymm (within _ _ _) (Nat.le_trans (Nat.le_of_eq done.symm) (more s n le))

/-- Compute all greedy frontiers, stopping on success or at the first hole. -/
def walk : Nat → Nat → List Nat
  | 0,k => [k]
  | f+1,k =>
      let e := reach s n k
      if k < e then k :: walk f e else [k]

def route := walk s n n 0

theorem walk_spec (f t : Nat) (fuel : n ≤ through s n t + f) :
    ∃ d, t ≤ d ∧ (walk s n f (through s n t)).length = d-t+1 ∧
      (∀ j, t ≤ j → j ≤ d → (walk s n f (through s n t))[j-t]? = some (through s n j)) ∧
      (∀ j, t ≤ j → j < d → through s n j < through s n (j+1)) ∧
      reach s n (through s n d) = through s n d := by
  induction f generalizing t with
  | zero =>
    refine ⟨t,Nat.le_refl _,by simp [walk],?_,by intros; omega,?_⟩
    · intro j a b
      simp [walk,show j = t by omega]
    · have hi := within s n (t+1)
      change reach s n (through s n t) ≤ n at hi
      exact Nat.le_antisymm (by omega) (advance _ _ _)
  | succ f ih =>
    rw [walk]
    split
    · rename_i l
      change through s n t < through s n (t+1) at l
      obtain ⟨d,td,len,atj,rise,last⟩ := ih (t+1) (by omega)
      refine ⟨d,by omega,?_,?_,?_,last⟩
      · rw [List.length_cons]
        change (walk s n f (through s n (t+1))).length + 1 = _
        omega
      · intro j a b
        by_cases eq : j = t
        · simp [eq]
        rw [show j-t = (j-(t+1))+1 by omega,List.getElem?_cons_succ]
        exact atj _ (by omega) b
      · intro j a b
        by_cases eq : j = t
        · rwa [eq]
        · exact rise _ (by omega) b
    · rename_i l
      refine ⟨t,Nat.le_refl _,by simp,?_,by intros; omega,
        Nat.le_antisymm (Nat.le_of_not_gt l) (advance _ _ _)⟩
      intro j a b
      simp [show j = t by omega]


def rounds := (route s n).length - 1

theorem terminal :
    reach s n (through s n (rounds s n)) = through s n (rounds s n) ∧
    (∀ j, j ≤ rounds s n → (route s n)[j]? = some (through s n j)) ∧
    (∀ j, j < rounds s n → through s n j < through s n (j+1)) := by
  obtain ⟨d,_,len,atj,rise,last⟩ := walk_spec s n n 0 (by simp)
  have e : rounds s n = d := by
    unfold rounds route
    change (walk s n n (through s n 0)).length - 1 = d
    omega
  rw [e]
  exact ⟨last,fun j => atj j (Nat.zero_le _),fun j => rise j (Nat.zero_le _)⟩

theorem compile :
    ((through s n (rounds s n) = n) ∧ ∀ d, Feasible s n d ↔ rounds s n ≤ d) ∨
    (through s n (rounds s n) < n ∧
      (∀ i, i ∈ s.people → s.view i (through s n (rounds s n)) = false) ∧
      ∀ d, ¬ Feasible s n d) := by
  obtain ⟨last,_,rise⟩ := terminal s n
  by_cases done : through s n (rounds s n) = n
  · exact Or.inl ⟨done,shortest s n done (fun j h =>
      Nat.lt_of_lt_of_le (rise _ h) (within _ _ _))⟩
  · have l := Nat.lt_of_le_of_ne (within _ _ _) done
    have missing := stalled s n l last
    refine Or.inr ⟨l,missing,?_⟩
    intro d okd
    obtain ⟨i,m,v⟩ := (eventually s n).mp ⟨d,okd⟩ _ l
    simp [missing i m] at v

end Delegation.First
