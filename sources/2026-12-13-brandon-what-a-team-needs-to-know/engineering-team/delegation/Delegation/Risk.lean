import Delegation.Pareto
import Delegation.Counting

/-!
Once the frontier is built, teams can change caps and optimize any
monotone evaluation, including regret against a specialist who knows
which account will matter. The score is chosen outside the recurrence.
-/
namespace Delegation.Pareto

variable {k : Nat} {X : Type} {G : Goal k X} {xs : List (Row k X)}

def Monotone (f : Cost k → Nat) := ∀ u v, Le u v → f u ≤ f v

def Accepts (f : Cost k → Bool) := ∀ u v, Le u v → f v = true → f u = true

def eligible (cap : Cost k) (v : Cost k) := decide (Le v cap)

theorem hard_caps (cap : Cost k) : Accepts (eligible cap) := by
  intro u v le ok
  exact decide_eq_true (transitive le (of_decide_eq_true ok))

def rank (xs : List (Row k X)) (ok : Cost k → Bool) (f : Cost k → Nat) :=
  (xs.filter (fun z => ok z.1)).map (fun z => (f z.1,z))

def choose (xs : List (Row k X)) (ok : Cost k → Bool) (f : Cost k → Nat) :=
  Score.best (rank xs ok f)

theorem choose_opt {ok : Cost k → Bool} {f : Cost k → Nat} (front : Frontier G xs)
    (admissible : Accepts ok) (mono : Monotone f) {v : Nat} {z : Row k X}
    (ans : choose xs ok f = some (v,z)) :
    G z ∧ ok z.1 = true ∧ f z.1 = v ∧ ∀ y, G y → ok y.1 = true → v ≤ f y.1 := by
  obtain ⟨hit,least⟩ := Score.best_spec ans
  obtain ⟨w,mem,e⟩ := List.mem_map.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨here,good⟩ := List.mem_filter.mp mem
  refine ⟨front.sound _ here,good,rfl,?_⟩
  intro y valid allowed
  obtain ⟨x,old,le⟩ := front.covers _ valid
  have candidate : (f x.1,x) ∈ rank xs ok f := List.mem_map.mpr
    ⟨x,List.mem_filter.mpr ⟨old,admissible _ _ le allowed⟩,rfl⟩
  exact Nat.le_trans (least _ candidate) (mono _ _ le)

theorem choose_none {ok : Cost k → Bool} (front : Frontier G xs) (admissible : Accepts ok)
    (f : Cost k → Nat) :
    choose xs ok f = none ↔ ¬∃ y, G y ∧ ok y.1 = true := by
  rw [choose,Score.best_none]
  constructor
  · rintro empty ⟨y,valid,allowed⟩
    obtain ⟨x,old,le⟩ := front.covers _ valid
    have candidate : (f x.1,x) ∈ rank xs ok f := List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨old,admissible _ _ le allowed⟩,rfl⟩
    rw [empty] at candidate
    contradiction
  · intro no
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z mem
    obtain ⟨x,here,_⟩ := List.mem_map.mp mem
    obtain ⟨inList,good⟩ := List.mem_filter.mp here
    exact no ⟨x,front.sound _ inList,good⟩

def welcome (_ : Cost k) := true

theorem all_eligible : Accepts (welcome (k := k)) := fun _ _ _ _ => rfl

def ideal (xs : List (Row k X)) : Cost k :=
  fun i => ((choose xs welcome (fun v => v i)).map Prod.fst).getD 0

theorem best_account (front : Frontier G xs) (live : ∃ z, G z) (i : Fin k) :
    (∃ z, G z ∧ z.1 i = ideal xs i) ∧ ∀ z, G z → ideal xs i ≤ z.1 i := by
  rw [ideal]
  cases ans : choose xs welcome (fun v => v i) with
  | none =>
    obtain ⟨z,h⟩ := live
    exact ((choose_none front all_eligible _).mp ans ⟨z,h,rfl⟩).elim
  | some pair =>
    obtain ⟨v,z⟩ := pair
    have h := choose_opt front all_eligible (fun _ _ le => le i) ans
    exact ⟨⟨z,h.1,h.2.2.1⟩,fun x m => h.2.2.2 x m rfl⟩

def worst (v : Cost k) : List (Fin k) → Nat
  | [] => 0
  | i::is => max (v i) (worst v is)

theorem worst_iff (v : Cost k) (is : List (Fin k)) (b : Nat) :
    worst v is ≤ b ↔ ∀ i, i ∈ is → v i ≤ b := by
  induction is with
  | nil => simp [worst]
  | cons i is ih => simp [worst,Nat.max_le,ih]

def regret (base v : Cost k) := worst (fun i => v i - base i) (List.finRange k)

theorem regret_iff (base v : Cost k) (b : Nat) :
    regret base v ≤ b ↔ ∀ i, v i ≤ base i + b := by
  rw [regret,worst_iff]
  simp [Nat.sub_le_iff_le_add,Nat.add_comm,Counting.all_fin]

theorem regret_mono (base : Cost k) : Monotone (regret base) := by
  intro u v le
  rw [regret_iff]
  have high := (regret_iff base v _).mp (Nat.le_refl _)
  exact fun i => Nat.le_trans (le i) (high i)

def robust (xs : List (Row k X)) := choose xs welcome (regret (ideal xs))

/-- The bound holds against every specialist, even a different one for
each coordinate. Any smaller number fails somewhere for every plan. -/
theorem minimax (front : Frontier G xs) {v : Nat} {z : Row k X} (hit : robust xs = some (v,z)) :
    G z ∧ (∀ y, G y → ∀ i, z.1 i ≤ y.1 i + v) ∧
      ∀ u, u < v → ∀ x, G x → ∃ y, G y ∧ ∃ i, y.1 i + u < x.1 i := by
  have win := choose_opt front all_eligible (regret_mono (ideal xs)) hit
  have spec := best_account front ⟨z,win.1⟩
  refine ⟨win.1,?_,?_⟩
  · intro y valid i
    have le := (regret_iff _ _ _).mp (Nat.le_of_eq win.2.2.1) i
    exact Nat.le_trans le (Nat.add_le_add_right ((spec i).2 y valid) v)
  · intro u less x valid
    apply Classical.byContradiction
    intro no
    have bound : regret (ideal xs) x.1 ≤ u := by
      rw [regret_iff]
      intro i
      obtain ⟨y,hy,eq⟩ := (spec i).1
      rw [← eq]
      exact Nat.le_of_not_gt (fun beat => no ⟨y,hy,i,beat⟩)
    exact Nat.not_lt_of_le (Nat.le_trans (win.2.2.2 x valid rfl) bound) less

end Delegation.Pareto
