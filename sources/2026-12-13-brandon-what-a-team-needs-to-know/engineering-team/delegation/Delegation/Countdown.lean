import Delegation.Minimize

/-!
Every additional unit in the distinguishing horizon can cost exactly
one extra state. An expiring status badge attains the additive lower bound.
-/
namespace Delegation.Countdown
open Memory Suffix

def timer (n : Nat) : Machine (Fin (n+2)) Unit Bool where
  advance x _ := ⟨x.val-1,by omega⟩
  report x := decide (x.val = 0)

def ticks (n : Nat) : Catalog (Fin (n+2)) Unit where
  states := List.finRange _
  events := [()]
  allS := Counting.all_fin
  allE x := by cases x; exact List.mem_cons_self

def a (n : Nat) : Fin (n+2) := ⟨n,by omega⟩
def b (n : Nat) : Fin (n+2) := ⟨n+1,by omega⟩

theorem after (n : Nat) (x : Fin (n+2)) (events : List Unit) :
    response (timer n) x events = true ↔ x.val ≤ events.length := by
  induction events generalizing x with
  | nil => simp [response,timer]
  | cons u us ih =>
    change response (timer n) ((timer n).advance x u) us = true ↔ _
    rw [ih,List.length_cons]
    change x.val-1 ≤ _ ↔ _
    omega

theorem long (n : Nat) :
    ∃ events, exampleFor (timer n) (ticks n) (a n) (b n) = some events ∧ events.length = n := by
  let us := List.replicate n ()
  have yes : response (timer n) (a n) us = true :=
    (after _ _ _).mpr (by simp [us,a])
  have no : response (timer n) (b n) us ≠ true := by simp [ne_eq,after,us,b]
  have diff : response (timer n) (a n) us ≠ response (timer n) (b n) us :=
    fun eq => no (eq.symm.trans yes)
  cases out : exampleFor (timer n) (ticks n) (a n) (b n) with
  | none => exact (diff (congrFun ((test_iff _ _ _ _).mp out) us)).elim
  | some es =>
    obtain ⟨_,apart,low⟩ := shortest _ _ out
    have hi := low us diff
    simp only [us,List.length_replicate] at hi
    refine ⟨es,rfl,?_⟩
    by_cases short : es.length < n
    · apply (apart _).elim
      apply Bool.eq_iff_iff.mpr
      rw [after,after]
      simp [a,b]
      omega
    · omega

theorem visible_iff {S E Y : Type} (t : Machine S E Y) [DecidableEq Y] (x y : S)
    (diff : t.report x ≠ t.report y) (c : Catalog S E) :
    2 ≤ visible t c := by
  let r := relation t c 0
  let xs := Classes.reps r c.states
  have hx : Classes.label r x xs < xs.length := by
    obtain ⟨z,m,eq⟩ := Classes.covers r (c.allS x)
    exact Classes.found r m eq
  have hy : Classes.label r y xs < xs.length := by
    obtain ⟨z,m,eq⟩ := Classes.covers r (c.allS y)
    exact Classes.found r m eq
  have different : Classes.label r x xs ≠ Classes.label r y xs := by
    intro e
    exact diff ((link _ _ _ _ _).mp ((Classes.label_iff r hx).mp e) [] (Nat.le_refl _))
  change 2 ≤ xs.length
  omega

theorem attained (n : Nat) :
    visible (timer n) (ticks n) = 2 ∧
    (keep (timer n) (ticks n)).length = n+2 ∧
    (∀ m, Size (timer n) m ↔ n+2 ≤ m) := by
  obtain ⟨es,test,len⟩ := long n
  have lower := visible_iff (timer n) ⟨0,by omega⟩ (b n) (by simp [timer,b]) (ticks n)
  have memory := memory_from_delay _ _ test
  have bound : (keep (timer n) (ticks n)).length ≤ (ticks n).states.length :=
    upper _ _ _
  have eq : (ticks n).states.length = n+2 := List.length_finRange
  have size : (keep (timer n) (ticks n)).length = n+2 := by omega
  exact ⟨by omega,size,fun m => by rw [exact_memory _ (ticks n) (a n),size]⟩

end Delegation.Countdown
