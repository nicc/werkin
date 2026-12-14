import Delegation.Counter

namespace Delegation.Counter
open Planner Experiment Attractor
variable {n : Nat}

/-- true permits a legal completion when all components are clear.
false demands perpetual operation of a maintenance command. -/
def task (n : Nat) (halt : Bool) : Task (Site n) (Fin n) Unit where
  actions := [()]
  moves := List.finRange n
  ok w _ := halt && !w.2
  after q w b := if !b && permitted q w.1 w.2 then [(w.1,write q w.1 w.2)] else []
  extra _ := 0

def current (x : Flag n) : List (Site n) :=
  (List.finRange n).map fun i => (i,x i)

def allStates (n : Nat) : List (Site n) :=
  current (fun _ => false) ++ current (fun _ => true)

theorem size (n : Nat) : (allStates n).length = 2*n := by
  simp [allStates,current,Nat.two_mul]

theorem covers (w : Site n) : w ∈ allStates n := by
  rcases w with ⟨i,b⟩
  cases b
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,Counting.all_fin _,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,Counting.all_fin _,rfl⟩))

theorem each {x : Flag n} {P : Site n → Prop} :
    (∀ w, w ∈ current x → P w) ↔ ∀ i, P (i,x i) := by
  constructor
  · exact fun h i => h _ (List.mem_map.mpr ⟨i,Counting.all_fin i,rfl⟩)
  · intro h w mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact h i

theorem complete (n : Nat) (halt : Bool) : Full (task n halt) :=
  ⟨fun a => by cases a; exact List.mem_cons_self,Counting.all_fin⟩

theorem live_iff (halt : Bool) (x : Flag n) (q i : Fin n) :
    live (task n halt) q (i,x i) = true ↔ permitted q i (x i) = true := by
  cases h : permitted q i (x i) <;> simp [live,task,h]

theorem clear (x : Flag n) (d : Nat) (a : Unit) :
    Sure (task n true) (current x) d (.stop a) ↔ rank n x = 0 := by
  rw [Sure,each,zero_iff]
  simp [Meets,task]

theorem unit_step (x : Flag n) (d : Nat) (q : Fin n) (l r : Plan (Fin n) Unit) :
    Sure (task n true) (current x) d (.ask q l r) ↔
      Ready x q ∧ 0 < d ∧ Sure (task n true) (current (change x q)) (d-1) l := by
  simp only [Sure,each]
  constructor
  · intro ok
    have ready : Ready x q := fun i => (live_iff true x q i).mp (ok i).1
    refine ⟨ready,(ok q).2.1,?_⟩
    intro i
    apply (ok i).2.2.1
    simp [task,ready i,change]
  · rintro ⟨ready,pos,next⟩ i
    refine ⟨(live_iff _ _ _ _).mpr (ready i),pos,?_,?_⟩
    · intro u mem
      have eq : u = (i,change x q i) := by simpa [task,ready i,change] using mem
      exact eq.symm ▸ next i
    · simp [task]

theorem unavoidable {x : Flag n} {d : Nat} {p : Plan (Fin n) Unit}
    (ok : Sure (task n true) (current x) d p) : rank n x ≤ d := by
  induction p generalizing x d with
  | stop a => rw [(clear x d a).mp ok]; omega
  | ask q l r il ir =>
    obtain ⟨ready,paid,left⟩ := (unit_step _ _ _ _ _).mp ok
    have eq := decreases x q ready
    have pre := il left
    omega

theorem enough (x : Flag n) (d : Nat) :
    Possible (task n true) (current x) d ↔ rank n x ≤ d := by
  refine ⟨fun ⟨_,ok⟩ => unavoidable ok,?_⟩
  induction d generalizing x with
  | zero =>
    intro le
    exact ⟨.stop (),(clear _ _ _).mpr (by omega)⟩
  | succ d ih =>
    intro le
    by_cases zero : rank n x = 0
    · exact ⟨.stop (),(clear _ _ _).mpr zero⟩
    obtain ⟨q,ready⟩ := can_move x (by omega)
    have eq := decreases x q ready
    obtain ⟨p,win⟩ := ih (change x q) (by omega)
    exact ⟨.ask q p (.stop ()),(unit_step _ _ _ _ _).mpr ⟨ready,by omega,win⟩⟩

/-- A linear description in components gives an exponential time
requirement. No public observation ever branches. -/
theorem exponential (n d : Nat) :
    Possible (task n true) (current (initial n)) d ↔ 2^n ≤ d + 1 := by
  rw [enough]
  have := full_rank n
  omega

theorem example_twenty :
    Possible (task 20 true) (current (initial 20)) 1048575 ∧
    ¬ Possible (task 20 true) (current (initial 20)) 1048574 := by
  rw [exponential,exponential]
  decide

end Delegation.Counter
