import Delegation.Maintenance

/-!
Removing the final sign-off turns the same deterministic dynamics into
a delayed safety failure. The number of safe prefixes before the failure
is exact even for arbitrary history strategies.
-/
namespace Delegation.Counter
open Experiment Attractor
variable {n : Nat}

theorem cannot_finish (pos : 0 < n) (x : Flag n) (k : Nat) (p : Policy (Fin n) Unit) :
    Guards (task n false) (k+1) (current x) p ↔
    ∃ q, p [] = some (.inr q) ∧ Ready x q ∧
      Guards (task n false) k (current (change x q)) (tail p false) := by
  simp only [Guards,each]
  cases e : p [] with
  | none =>
    simp [SafeAt,e]
    exact ⟨⟨0,pos⟩,trivial⟩
  | some z =>
    cases z with
    | inl u =>
      simp [SafeAt,e,task]
      exact ⟨⟨0,pos⟩,trivial⟩
    | inr q =>
      simp only [SafeAt,e,Option.some.injEq,Sum.inr.injEq]
      constructor
      · intro ok
        have ready : Ready x q := fun i => (live_iff _ x q i).mp (ok i).1
        refine ⟨q,rfl,ready,?_⟩
        intro i
        apply (ok i).2.1
        simp [task,change,ready i]
      · rintro ⟨_,rfl,ready,ok⟩ i
        refine ⟨(live_iff _ x q i).mpr (ready i),?_,?_⟩
        · intro u mem
          have eq : u = (i,change x q i) := by simpa [task,change,ready i] using mem
          exact eq.symm ▸ ok i
        · simp [task]

def prepend (q : Fin n) (p : Policy (Fin n) Unit) : Policy (Fin n) Unit
  | [] => some (.inr q)
  | _::bs => p bs

theorem lasts (pos : 0 < n) (x : Flag n) (k : Nat) :
    (∃ p, Guards (task n false) k (current x) p) ↔ k ≤ rank n x := by
  induction k generalizing x with
  | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨fun _ => none,fun _ _ => trivial⟩⟩
  | succ k ih =>
    constructor
    · rintro ⟨p,win⟩
      obtain ⟨q,_,ready,next⟩ := (cannot_finish pos x k p).mp win
      have le := (ih _).mp ⟨_,next⟩
      have eq := decreases _ _ ready
      omega
    · intro bound
      obtain ⟨q,ready⟩ := can_move x (by omega)
      have eq := decreases _ _ ready
      obtain ⟨p,win⟩ := (ih (change x q)).mpr (by omega)
      exact ⟨prepend q p,(cannot_finish pos x k _).mpr ⟨q,rfl,ready,win⟩⟩

theorem exponential_break (pos : 0 < n) (k : Nat) :
    (∃ p, Guards (task n false) k (current (initial n)) p) ↔ k < 2^n := by
  rw [lasts pos]
  have := full_rank n
  omega

end Delegation.Counter
