import Delegation.Peel

/-!
An exact decision and synthesis procedure for simultaneous expected
completion targets. Failure returns a subset certificate. Success
returns explicitly weighted permutations. No LP solver is trusted.
-/
namespace Delegation.Completion
open Lottery Subset Load

variable {X : Type} [DecidableEq X] (g : Suite X)
variable {ws : List X} {u : X → Nat}

def solve : Nat → List X → (X → Nat) → Deck X
  | 0,ws,_ => point ws
  | _+1,[],_ => point []
  | _+1,[i],_ => point [i]
  | n+1,i::j::xs,u => combine g (solve n) (i::j::xs) u i j

theorem trivial_order (small : ws.length ≤ 1) (ok : Legal g ws u) :
    Meets g ws u (point ws) := by
  refine ⟨by rw [point_size]; decide,point_good (.refl _),?_⟩
  intro i mem
  rw [at_point,point_size,Nat.one_mul]
  have eq : [i] = ws := (List.singleton_sublist.mpr mem).eq_of_length_le small
  subst ws
  have h := ok [i] (single mem)
  rw [one] at h
  simpa [total,price,finish] using h

theorem realizes {n : Nat} (room : ws.length ≤ n) (clean : ws.Nodup) (ok : Legal g ws u) :
    Meets g ws u (solve g n ws u) := by
  induction n generalizing ws u with
  | zero => exact trivial_order g (by omega) ok
  | succ n ih =>
    have sub : Smaller g (solve g n) ws :=
      fun _ h c _ legal => ih (by omega) c legal
    match ws with
    | [] => exact trivial_order g (by simp) ok
    | [i] => exact trivial_order g (by simp) ok
    | i::j::xs =>
      have ne : i ≠ j := fun eq => (List.nodup_cons.mp clean).1 (by simp [eq])
      exact combined g sub clean ok (by simp) (by simp) ne

theorem exact (clean : ws.Nodup) (u : X → Nat) :
    (∃ l, Meets g ws u l) ↔ Legal g ws u :=
  ⟨fun ⟨_,done⟩ => necessary g clean done,
    fun ok => ⟨_,realizes g (Nat.le_refl _) clean ok⟩⟩

def conflict (ws : List X) (u : X → Nat) :=
  (Experiment.subsets ws).find? (fun xs => decide (total xs u < need g xs))

omit [DecidableEq X] in
theorem witness (clean : ws.Nodup) {xs : List X} (bad : conflict g ws u = some xs) :
    Part xs ws ∧ total xs u < need g xs :=
  ⟨parts clean (List.mem_of_find?_eq_some bad),by have h := List.find?_some bad; simpa using h⟩

theorem feasible (clean : ws.Nodup) : conflict g ws u = none ↔ Legal g ws u := by
  constructor
  · intro miss xs sub
    obtain ⟨mem,p⟩ := included clean sub
    have no := List.find?_eq_none.mp miss _ mem
    simp [need_perm g p,Sums.perm p] at no
    exact no
  · intro good
    apply List.find?_eq_none.mpr
    intro xs h
    simp [Nat.not_lt_of_ge (good _ (parts clean h))]

def design (ws : List X) (u : X → Nat) : Except (List X) (Deck X) :=
  match conflict g ws u with
  | some xs => .error xs
  | none => .ok (solve g ws.length ws u)

theorem built (clean : ws.Nodup) {l : Deck X} (hit : design g ws u = .ok l) :
    Meets g ws u l := by
  rw [design] at hit
  split at hit
  · contradiction
  · rename_i h
    cases hit; exact realizes g (Nat.le_refl _) clean ((feasible g clean).mp h)

theorem failed (clean : ws.Nodup) {xs : List X} (miss : design g ws u = .error xs) :
    Part xs ws ∧ total xs u < need g xs ∧ ¬ ∃ l, Meets g ws u l := by
  rw [design] at miss
  split at miss
  · rename_i h
    cases miss
    obtain ⟨sub,small⟩ := witness g clean h
    exact ⟨sub,small,fun ok => Nat.not_lt_of_le ((exact g clean u).mp ok _ sub) small⟩
  · contradiction

end Delegation.Completion
