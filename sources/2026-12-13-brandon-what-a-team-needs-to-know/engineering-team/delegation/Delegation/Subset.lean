import Delegation.Belief
import Delegation.Sums

/-! A subset is a list without repetition. Lists describe execution
orders as well as sets. Constraints are invariant under permutations. -/
namespace Delegation.Subset
open Load

variable {X : Type} {ws xs ys zs : List X} {i : X}

def Part (xs ws : List X) := xs.Nodup ∧ xs ⊆ ws

theorem full (ok : ws.Nodup) : Part ws ws := ⟨ok,fun _ h => h⟩

theorem single (mem : i ∈ ws) : Part [i] ws :=
  ⟨by simp,(List.singleton_sublist.mpr mem).subset⟩

theorem nested (a : Part xs ys) (b : Part ys ws) : Part xs ws :=
  ⟨a.1,fun _ h => b.2 (a.2 h)⟩

theorem generated (mem : xs ∈ Experiment.subsets ws) : xs.Sublist ws := by
  induction ws generalizing xs with
  | nil =>
    simp [Experiment.subsets] at mem
    subst xs; exact List.Sublist.refl _
  | cons w ws ih =>
    rw [Experiment.subsets,List.mem_append] at mem
    rcases mem with sub|m
    · exact (ih sub).cons _
    · obtain ⟨ys,h,rfl⟩ := List.mem_map.mp m
      exact (ih h).cons₂ _

theorem parts (ok : ws.Nodup) (mem : xs ∈ Experiment.subsets ws) : Part xs ws :=
  ⟨(generated mem).nodup ok,(generated mem).subset⟩

variable [DecidableEq X]

theorem perm (a : xs.Nodup) (b : ys.Nodup) (eq : ∀ i, i ∈ xs ↔ i ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons i is => have h := (eq i).mpr List.mem_cons_self; contradiction
  | cons x xs ih =>
    have hit := (eq _).mp List.mem_cons_self
    have p := List.perm_cons_erase hit
    have clean := (List.nodup_cons.mp (p.nodup b)).2
    obtain ⟨miss,nodup⟩ := List.nodup_cons.mp a
    refine (List.Perm.cons x (ih nodup clean ?_)).trans p.symm
    intro i
    by_cases e : i = x
    · subst i; simp [miss,b.not_mem_erase (a := x)]
    · simpa [List.mem_erase_of_ne e,e] using eq i

def retain (ws xs : List X) := ws.filter (fun i => decide (i ∈ xs))
def rest (ws xs : List X) := ws.filter (fun i => decide (i ∉ xs))

theorem included (ok : ws.Nodup) (a : Part xs ws) :
    retain ws xs ∈ Experiment.subsets ws ∧ (retain ws xs).Perm xs := by
  refine ⟨Experiment.subset_list _ _,perm (List.filter_sublist.nodup ok) a.1 ?_⟩
  intro i
  simp only [retain,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨a.2 h,h⟩⟩

theorem remaining (ok : ws.Nodup) (xs : List X) : Part (rest ws xs) ws :=
  ⟨List.filter_sublist.nodup ok,List.filter_sublist.subset⟩

theorem outside : i ∈ rest ws xs ↔ i ∈ ws ∧ i ∉ xs := by simp [rest]

theorem joined (a : Part xs ws) (b : Part ys (rest ws xs)) : Part (xs ++ ys) ws := by
  refine ⟨List.pairwise_append.mpr ⟨a.1,b.1,?_⟩,?_⟩
  · intro i hi j hj eq
    exact (outside.mp (b.2 hj)).2 (eq ▸ hi)
  · intro i hi
    exact (List.mem_append.mp hi).elim (fun h => a.2 h) (fun h => (outside.mp (b.2 h)).1)

theorem partition (ok : ws.Nodup) (a : Part xs ws) : (xs ++ rest ws xs).Perm ws := by
  have nodup := (remaining ok xs).1
  apply perm (joined a (full nodup)).1 ok
  intro i
  rw [List.mem_append,outside]
  by_cases h : i ∈ xs
  · simp [h,a.2 h]
  · simp [h]

theorem smaller (ok : ws.Nodup) (a : Part xs ws) (nonempty : i ∈ xs)
    {j : X} (other : j ∈ ws) (out : j ∉ xs) :
    xs.length < ws.length ∧ (rest ws xs).length < ws.length := by
  have sizes := (partition ok a).length_eq
  have left := List.length_pos_of_mem nonempty
  have right := List.length_pos_of_mem ((outside (xs := xs)).mpr ⟨other,out⟩)
  rw [List.length_append] at sizes
  omega

theorem split_cost (ok : ws.Nodup) (a : Part xs ws) (f : X → Nat) :
    total ws f = total xs f + total (rest ws xs) f :=
  (Sums.perm (partition ok a).symm f).trans (Sums.append _ _ _)

end Delegation.Subset
