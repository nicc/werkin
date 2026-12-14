import Delegation.Controller

/-!
A row can be replaced by another instruction for the same kind of
job if that row requires no more of any account. The resulting controller
remains closed even when substitutions create new cycles.
-/
namespace Delegation.Energy
open Dickson

variable {d k : Nat} {Q : Type}

def thin : Table d k Q → Table d k Q
  | [] => []
  | z::zs =>
    let rest := thin zs
    if rest.any (fun y => decide (Below y.1 z.1)) then rest
    else z :: rest.filter (fun y => decide (¬Below z.1 y.1))

def LeanRows (xs : Table d k Q) :=
  xs.Pairwise fun x y => ¬Below x.1 y.1 ∧ ¬Below y.1 x.1

theorem reduced (xs : Table d k Q) :
    (thin xs).Sublist xs ∧ LeanRows (thin xs) ∧
      ∀ z, z ∈ xs → ∃ y, y ∈ thin xs ∧ Below y.1 z.1 := by
  induction xs with
  | nil => exact ⟨.refl _,List.Pairwise.nil,fun _ h => False.elim (by cases h)⟩
  | cons z zs ih =>
    rw [thin]
    split
    · rename_i old
      refine ⟨ih.1.cons _,ih.2.1,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl|present
      · obtain ⟨x,here,ok⟩ := List.any_eq_true.mp old
        exact ⟨x,here,of_decide_eq_true ok⟩
      · exact ih.2.2 _ present
    · rename_i fresh
      refine ⟨(List.filter_sublist.trans ih.1).cons₂ _,List.pairwise_cons.mpr
        ⟨?_,List.Pairwise.filter _ ih.2.1⟩,?_⟩
      · intro y mem
        obtain ⟨present,notWorse⟩ := List.mem_filter.mp mem
        exact ⟨of_decide_eq_true notWorse,fun low =>
          fresh (List.any_eq_true.mpr ⟨y,present,decide_eq_true low⟩)⟩
      · intro y mem
        rcases List.mem_cons.mp mem with rfl|tail
        · exact ⟨_,List.mem_cons_self,below_refl _⟩
        obtain ⟨x,here,low⟩ := ih.2.2 _ tail
        by_cases drop : Below z.1 x.1
        · exact ⟨z,List.mem_cons_self,below_trans drop low⟩
        · exact ⟨x,List.mem_cons_of_mem _ (List.mem_filter.mpr
            ⟨here,decide_eq_true drop⟩),low⟩

theorem redirect {xs : Table d k Q} {x : Position d k} (h : covers (xs.map Prod.fst) x) :
    covers ((thin xs).map Prod.fst) x := by
  obtain ⟨y,mem,le⟩ := h
  obtain ⟨z,orig,rfl⟩ := List.mem_map.mp mem
  obtain ⟨u,here,low⟩ := (reduced xs).2.2 z orig
  exact ⟨u.1,List.mem_map.mpr ⟨u,here,rfl⟩,below_trans low le⟩

variable (g : Work d k Q)

theorem closed_thin {xs : Table d k Q} (loop : Closed g xs) : Closed g (thin xs) := by
  intro z mem
  obtain ⟨move,good⟩ := loop z ((reduced xs).1.subset mem)
  exact ⟨move,fun b => ⟨(good b).1,redirect (good b).2⟩⟩

def install (x : Position d k) : Verdict d k Q := (plan g x).map thin

theorem installed {x : Position d k} {rows : Table d k Q} (hit : install g x = .ok rows) :
    covers (rows.map Prod.fst) x ∧ Closed g rows ∧ LeanRows rows := by
  unfold install at hit
  cases e : plan g x with
  | error n => rw [e] at hit; contradiction
  | ok ys =>
    rw [e] at hit
    have eq : thin ys = rows := Except.ok.inj hit
    subst rows
    obtain ⟨start,loop⟩ := positive g e
    exact ⟨redirect start,closed_thin g loop,(reduced _).2.1⟩

theorem refused {x : Position d k} {n : Nat} (hit : install g x = .error n) :
    ¬Alive g n x := by
  unfold install at hit
  cases e : plan g x with
  | error m =>
    rw [e] at hit
    have eq : m = n := Except.error.inj hit
    subst m
    exact negative g e
  | ok ys => rw [e] at hit; contradiction

end Delegation.Energy
