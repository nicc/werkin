import Delegation.Belief

/-!
A deadline-free optimizer for finite hidden state spaces. Even with
heterogeneous positive durations, optimal WORST TIME can be achieved
by a tree of height strictly below the number of belief sets. Slots
represent feasible residual problems, not time units.
-/
namespace Delegation.Experiment
open Planner

variable {W Q A : Type} (t : Task W Q A)

theorem easier {xs ys : List W} (inc : xs ⊆ ys) {d : Nat} :
    Possible t ys d → Possible t xs d :=
  fun ⟨p,win⟩ => ⟨p,subset t inc win⟩

theorem later (all : Full t) {xs : List W} {b d : Nat} (le : b ≤ d)
    (ok : Possible t xs b) : Possible t xs d := by
  obtain ⟨p,valid,cost⟩ := (exact_reduction t all _ _).mp ok
  exact ⟨p,sound t valid (Nat.le_trans cost le)⟩

/-- It suffices to cover the subproblems which are actually winnable
within the original time budget. -/
def Represents (d : Nat) (test : List (List W)) :=
  ∀ xs, Possible t xs d → ∃ ys, ys ∈ test ∧ Same xs ys

theorem remove_costly [DecidableEq W] (all : Full t)
    {d b : Nat} {tests : List (List W)} (cover : Represents t d tests)
    (le : b ≤ d) {expensive : List W} (slow : ¬ Possible t expensive b) :
    Represents t b (tests.erase expensive) := by
  intro xs win
  obtain ⟨ys,mem,same⟩ := cover xs (later t all le win)
  have ne : ys ≠ expensive := by
    intro eq
    subst ys
    exact slow (easier t (fun w hw => (same w).mpr hw) win)
  exact ⟨ys,(List.mem_erase_of_ne ne).mpr mem,same⟩

theorem shorten (all : Full t) {tests : List (List W)} {d : Nat} {ws : List W}
    (cover : Represents t d tests) (win : Possible t ws d) :
    ∃ p, Valid (game t) ws p ∧ span t p ≤ d ∧ height p < tests.length := by
  classical
  suffices main : ∀ n, ∀ (ss : List (List W)) (xs : List W) (b : Nat), ss.length = n →
      Represents t b ss → Possible t xs b →
      ∃ p, Valid (game t) xs p ∧ span t p ≤ b ∧ height p < ss.length by
    exact main _ tests ws d rfl cover win
  intro n
  induction n with
  | zero =>
    intro ss xs b len present ok
    obtain ⟨ys,mem,_⟩ := present xs ok
    simp [List.length_eq_zero_iff.mp len] at mem
  | succ n ih =>
    intro ss xs b len present ok
    obtain ⟨ys,mem,same⟩ := present xs ok
    obtain ⟨v,p,hit,le⟩ := improves t all (Nat.le_refl b) ok
    obtain ⟨_,valid,eq,_⟩ := finish t hit
    have best := (optimal t all hit).2.2
    cases p with
    | stop a => exact ⟨.stop a,valid,Nat.zero_le _,by rw [height,len]; omega⟩
    | ask q l r =>
      obtain ⟨move,left,right⟩ := valid
      rw [span] at eq
      let c := v - fee t q
      have earlier : c < v := by unfold c; rw [fee] at eq ⊢; omega
      have cannot : ¬ Possible t ys c := by
        intro possible
        have := best c (easier t (fun w hw => (same w).mp hw) possible)
        omega
      have smaller := remove_costly t all present (show c ≤ b by omega) cannot
      have size : (ss.erase ys).length = n := by
        rw [List.length_erase_of_mem mem,len]
        omega
      have leftWin : Possible t ((game t).next xs q false) c :=
        ⟨l,sound t left (by unfold c; omega)⟩
      have rightWin : Possible t ((game t).next xs q true) c :=
        ⟨r,sound t right (by unfold c; omega)⟩
      obtain ⟨l',vl,cl,hl⟩ := ih _ _ _ size smaller leftWin
      obtain ⟨r',vr,cr,hr⟩ := ih _ _ _ size smaller rightWin
      exact ⟨.ask q l' r',⟨move,vl,vr⟩,by rw [span]; unfold c at cl cr; omega,
        by rw [height]; omega⟩

def unbounded (size : Nat) (ws : List W) :=
  Score.solve (game t) (clock t) (size-1) ws

theorem covers_every_score (all : Full t) {tests : List (List W)} (cover : Covers tests)
    {ws : List W} {b : Nat} (win : Possible t ws b) :
    ∃ v p, unbounded t tests.length ws = some (v,p) ∧ v ≤ b := by
  obtain ⟨p,valid,cost,ht⟩ := shorten t all (tests := tests) (fun xs _ => cover xs) win
  have fit : Fits (game t) ws (tests.length-1) p := ⟨valid,by omega⟩
  obtain ⟨⟨v,q⟩,eq,low⟩ := Score.dominates (game t) (clock t) fit
  rw [charged] at low
  exact ⟨v,q,eq,Nat.le_trans low cost⟩

theorem deadline_free (all : Full t) {worlds : List W} (enum : ∀ w, w ∈ worlds)
    {ws : List W} {v : Nat} {p : Plan Q A}
    (hit : unbounded t (2^worlds.length) ws = some (v,p)) :
    Sure t ws v p ∧ height p < 2^worlds.length ∧ ∀ d, Possible t ws d → v ≤ d := by
  unfold unbounded at hit
  obtain ⟨⟨valid,len⟩,cost⟩ := Score.valid_result _ _ hit
  rw [charged] at cost
  have h : 0 < 2^worlds.length := Nat.two_pow_pos _
  change span t p = v at cost
  change height p ≤ _ at len
  refine ⟨sound t valid (by omega),by omega,?_⟩
  intro d win
  obtain ⟨u,q,also,le⟩ := covers_every_score t all (complete_tests enum) win
  rw [count,unbounded,hit] at also
  exact (Prod.mk.inj (Option.some.inj also)).1.symm ▸ le

theorem no_deadline (all : Full t) {worlds : List W} (enum : ∀ w, w ∈ worlds)
    (ws : List W) :
    unbounded t (2^worlds.length) ws = none ↔ ∀ d, ¬ Possible t ws d := by
  constructor
  · intro none d win
    obtain ⟨_,_,hit,_⟩ := covers_every_score t all (complete_tests enum) win
    rw [count,none] at hit
    contradiction
  · intro no
    cases result : unbounded t (2^worlds.length) ws with
    | none => rfl
    | some pair =>
      obtain ⟨v,p⟩ := pair
      exact (no v ⟨p,(deadline_free t all enum result).1⟩).elim

end Delegation.Experiment
