import Delegation.Planner

namespace Delegation.Planner

variable {X : Type}

/-- Ascending search over a small integer budget. Feasibility need not be monotone. -/
def least (f : Nat → Option X) : Nat → Option (Nat × X)
  | 0 => (f 0).map (fun x => (0,x))
  | n+1 =>
    match least f n with
    | some pair => some pair
    | none => (f (n+1)).map fun x => (n+1,x)

theorem least_none {f : Nat → Option X} {n : Nat} :
    least f n = none ↔ ∀ k, k ≤ n → f k = none := by
  induction n with
  | zero => simp [least]
  | succ n ih =>
    have step : least f (n+1) = none ↔ least f n = none ∧ f (n+1) = none := by
      cases h : least f n <;> simp [least,h]
    rw [step,ih]
    constructor
    · rintro ⟨prev,last⟩ k le
      rcases Nat.eq_or_lt_of_le le with e|lt
      · exact e ▸ last
      · exact prev k (Nat.le_of_lt_succ lt)
    · intro h
      exact ⟨fun k le => h k (by omega), h _ (Nat.le_refl _)⟩

theorem least_some {f : Nat → Option X} {n k : Nat} {x : X} (h : least f n = some (k,x)) :
    k ≤ n ∧ f k = some x ∧ ∀ j, j < k → f j = none := by
  induction n with
  | zero =>
    cases e : f 0 <;> simp [least,e] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Nat.le_refl _,e,by simp⟩
  | succ n ih =>
    cases pre : least f n with
    | some p =>
      simp only [least,pre,Option.some.injEq] at h
      obtain ⟨le,ok,lt⟩ := ih (pre.trans (congrArg some h))
      exact ⟨by omega,ok,lt⟩
    | none =>
      cases e : f (n+1) <;> simp [least,pre,e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨Nat.le_refl _,e, fun j lt => least_none.mp pre j (by omega)⟩

variable {S Q A : Type}

def optimize (g : Game S Q A) (start : Nat → S) (depth : Nat → Nat) (cap : Nat) :=
  least (fun b => search g (depth b) (start b)) cap

/-- The synthesized tree is feasible and cheaper budgets have no tree in
the allowed grammar. Menus, states and depth may vary with budget. -/
theorem optimize_minimal {g : Game S Q A} {start : Nat → S} {depth : Nat → Nat}
    {cap k : Nat} {p : Plan Q A} (h : optimize g start depth cap = some (k,p)) :
    k ≤ cap ∧ Fits g (start k) (depth k) p ∧
      ∀ j, j < k → ¬ Solvable g (start j) (depth j) := by
  obtain ⟨le,feasible,lower⟩ := least_some h
  exact ⟨le,search_sound g feasible,fun j lt => (failed_iff g _ _).mp (lower j lt)⟩

theorem optimize_none {g : Game S Q A} {start : Nat → S} {depth : Nat → Nat}
    {cap : Nat} :
    optimize g start depth cap = none ↔
      ∀ j, j ≤ cap → ¬ Solvable g (start j) (depth j) := by
  simp only [optimize,least_none,failed_iff]

end Delegation.Planner
