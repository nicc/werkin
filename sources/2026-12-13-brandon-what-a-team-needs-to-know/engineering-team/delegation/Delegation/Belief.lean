import Delegation.Runbook
import Delegation.Perpetual

/-!
The planner can use lists, including reordered or repeated worlds.
One test per subset of the finite universe still separates every
successive approximation and suffices for the finite-horizon bound.
-/
namespace Delegation.Experiment
open Planner Attractor Iteration
variable {W Q A : Type} (t : Task W Q A)

def Same (xs ys : List W) := ∀ u, u ∈ xs ↔ u ∈ ys

theorem same_update {xs ys : List W} (same : Same xs ys) (q : Q) (b : Bool) :
    Same (update t xs q b) (update t ys q b) := by
  intro u
  unfold Same at same
  simp only [updated,same]

theorem same_all {xs ys : List W} (same : Same xs ys) (f : W → Bool) :
    xs.all f = ys.all f := by
  unfold Same at same
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,same]

theorem same_terminal {xs ys : List W} (same : Same xs ys) :
    (game t).terminal xs = (game t).terminal ys := by
  apply List.filter_congr
  intro a _
  exact same_all same _

theorem same_moves {xs ys : List W} (same : Same xs ys) :
    (game t).moves xs = (game t).moves ys := by
  have eq : xs.isEmpty = ys.isEmpty := by
    unfold Same at same
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,same]
  simp only [game,eq,same_all same]

theorem same_stage {xs ys : List W} (same : Same xs ys) (seed : Bool) (n : Nat) :
    stage (game t) seed n xs = stage (game t) seed n ys := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    have e : good (game t) (stage (game t) seed n) xs =
        good (game t) (stage (game t) seed n) ys := by
      funext q
      have z := congr (congrArg Bool.and (ih (same_update t same q false))) (ih (same_update t same q true))
      exact z
    simp only [stage,advance,same_terminal t same,same_moves t same,e]

theorem same_control {xs ys : List W} (same : Same xs ys) (n : Nat) :
    sustain (game t) n xs = sustain (game t) n ys := by
  have e : good (game t) (stage (game t) true n) xs =
      good (game t) (stage (game t) true n) ys := by
    funext q
    have z := congr (congrArg Bool.and (same_stage t (same_update t same q false) true n))
      (same_stage t (same_update t same q true) true n)
    exact z
  simp only [sustain,choose,same_terminal t same,same_moves t same,e]

def subsets : List W → List (List W)
  | [] => [[]]
  | x :: xs => let ss := subsets xs; ss ++ ss.map (x :: ·)

theorem count (xs : List W) : (subsets xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem subset_list (xs : List W) (f : W → Bool) : xs.filter f ∈ subsets xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [subsets,List.filter_cons]
    cases f x
    · exact List.mem_append.mpr (.inl ih)
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

def Covers (test : List (List W)) := ∀ ws, ∃ ys, ys ∈ test ∧ Same ws ys

theorem complete_tests {worlds : List W} (enum : ∀ w, w ∈ worlds) : Covers (subsets worlds) := by
  classical
  intro ws
  refine ⟨_,subset_list worlds (fun w => decide (w ∈ ws)),?_⟩
  intro u
  simp [enum]

theorem separates {test : List (List W)} (cover : Covers test) (seed : Bool) :
    Separates test (stage (game t) seed) := by
  intro n localEq
  funext ws
  obtain ⟨ys,h,same⟩ := cover ws
  rw [same_stage t same seed n,localEq ys h,same_stage t same seed (n+1)]

theorem finite_completion (all : Full t) {worlds : List W} (enum : ∀ w, w ∈ worlds)
    (ws : List W) :
    (∃ b, Possible t ws b) ↔ stage (game t) false (2^worlds.length) ws = true := by
  rw [← count worlds,← bounded _ (separates t (complete_tests enum) false)]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨p,v,_⟩ := (exact_reduction t all ws b).mp h
    exact ⟨_,v⟩
  · rintro ⟨p,h⟩
    exact ⟨_,p,sound t h (Nat.le_refl _)⟩

end Delegation.Experiment
