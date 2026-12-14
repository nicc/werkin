import Delegation.Guarantee

/-!
A tight group of expected deadlines imposes a hard ordering on every
positive-weight seed. Before any unrelated check, the all-clear path
must visit every member once, in some order. The necessary prefix
cannot be bypassed by branching, duplication or randomization.
-/
namespace Delegation.Sums
open Load

variable {X : Type} {xs : List X} {f g : X → Nat}

theorem rigid (le : ∀ i, i ∈ xs → f i ≤ g i) (bound : total xs g ≤ total xs f) :
    ∀ i, i ∈ xs → f i = g i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := le _ List.mem_cons_self
    have rest : ∀ i, i ∈ xs → f i ≤ g i := fun i h => le _ (List.mem_cons_of_mem _ h)
    have b := mono rest
    change g x + total xs g ≤ f x + total xs f at bound
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · omega
    · exact ih rest (by omega) _ mem

end Delegation.Sums

namespace Delegation.Completion
open Load Lottery Subset

variable {X : Type} (g : Suite X) {xs ws : List X}

theorem tight_everywhere {A : Type} {l : Law A} {u : X → Nat}
    {cost : A → X → Nat} (bound : ∀ x, x ∈ l → Legal g ws (cost x.2))
    (targets : ∀ i, i ∈ ws → moment l (fun y => cost y i) ≤ size l * u i)
    (part : Part xs ws) (tight : total xs u = need g xs)
    {x : Nat × A} (mem : x ∈ l) (pos : 0 < x.1) :
    total xs (cost x.2) = need g xs := by
  have le : moment l (fun a => total xs (cost a)) ≤ moment l (fun _ => need g xs) := by
    rw [average,constant,← tight,← Sums.left]
    exact mono (fun i hi => targets i (part.2 hi))
  have fixed := Sums.rigid (xs := l)
    (f := fun x => x.1 * need g xs) (g := fun x => x.1 * total xs (cost x.2))
    (fun y m => Nat.mul_le_mul_left _ (bound _ m _ part)) le _ mem
  exact (Nat.eq_of_mul_eq_mul_left pos fixed).symm

variable [DecidableEq X]

theorem rigid_order (scale : 0 < g.scale) (positive : ∀ i, 0 < g.time i)
    (clean : xs.Nodup) (inRun : xs ⊆ ws) (tight : total xs (price g ws) = need g xs) :
    (ws.take xs.length).Perm xs := by
  induction ws generalizing xs with
  | nil =>
    have nil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun _ hi => List.not_mem_nil (inRun hi))
    subst xs; exact .nil
  | cons j js ih =>
    by_cases here : j ∈ xs
    · have p := List.perm_cons_erase here
      obtain ⟨out,distinct⟩ := List.nodup_cons.mp (p.nodup clean)
      have sub : xs.erase j ⊆ js := by
        intro i hi
        have listed := p.symm.subset (List.mem_cons_of_mem _ hi)
        exact (List.mem_cons.mp (inRun listed)).resolve_left (fun e => out (e ▸ hi))
      rw [need_perm g p,Sums.perm p] at tight
      change price g (j::js) j + total (xs.erase j) (price g (j::js)) =
        need g ([j] ++ xs.erase j) at tight
      rw [join,one,charge_tail g _ out] at tight
      have same : price g (j::js) j = fee g j (g.time j) := by simp [price,finish]
      have len : duration g [j] = g.time j := by simp [duration,total]
      rw [same,len] at tight
      have perm := ih distinct sub (by omega)
      rw [p.length_eq,List.length_cons,List.take_succ_cons]
      exact (List.Perm.cons j perm).trans p.symm
    · cases xs with
      | nil => simp
      | cons i is =>
        have sub : i::is ⊆ js := fun _ hi => (List.mem_cons.mp (inRun hi)).resolve_left
          (fun e => here (e ▸ hi))
        have bound := covered g clean sub
        rw [charge_tail g _ here] at tight
        have extra : 0 < fee g i (g.time j) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) scale) (positive i)) (positive j)
        have atLeast := Sums.item (fun a => fee g a (g.time j))
          (show i ∈ i::is from List.mem_cons_self)
        dsimp only at atLeast
        omega

end Delegation.Completion

namespace Delegation.Detection
open Completion Subset Load Lottery
variable {X : Type} [DecidableEq X] (g : Suite X) {xs ws : List X}
variable {l : Law (Policy X)} {h : X → Nat}

theorem mandatory (scale : 0 < g.scale) (positive : ∀ i, 0 < g.time i)
    (fair : Fair g ws h l) (part : Part xs ws) (tight : total xs (budget g h) = need g xs)
    {x : Nat × Policy X} (mem : x ∈ l) (pos : 0 < x.1) :
    ((spine x.2).take xs.length).Perm xs := by
  let cost := fun p i => fee g i (elapsed g (only i) p)
  have target (i : X) (hi : i ∈ ws) :
      moment l (fun p => cost p i) ≤ size l * budget g h i :=
    (bound_factor g _ (elapsed g (only i)) _ _ (positive i)).mpr
      (fair.timely i hi _ (by simp [only]))
  have eq := tight_everywhere g (cost := cost)
    (fun _ he => paid g (fair.valid _ he)) target part tight mem pos
  have sub : xs ⊆ spine x.2 := fun _ hi => demands (fair.valid _ mem) (part.2 hi)
  apply rigid_order _ scale positive part.1 sub
  apply Nat.le_antisymm _ (covered _ part.1 sub)
  rw [← eq]
  exact mono (fun i _ => Nat.mul_le_mul_left _ (necessary _ _ _))

end Delegation.Detection
