import Delegation.RootFaults

/-! Robustness without any disjoint pair. At the tight omission budget
each maximal omission set is compulsory, even though every two tests
can have many common failure sources. -/
namespace Delegation.Provenance

variable {R I : Type} {xs ys : List R} {n t : Nat}

theorem packed (clean : xs.Nodup) (cover : xs ⊆ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have h := cover List.mem_cons_self
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp clean
    have le := ih (ys := ys.erase x) tail (by
      intro i m
      have ne : i ≠ x := fun e => apart (e ▸ m)
      exact (List.mem_erase_of_ne ne).mpr (cover (List.mem_cons_of_mem _ m)))
    rw [List.length_erase_of_mem h] at le
    have positive := List.length_pos_of_mem h
    simp; omega

theorem saturate (clean : xs.Nodup) (cover : xs ⊆ ys) (length : ys.length ≤ xs.length) :
    ys ⊆ xs := by
  intro i m
  apply Classical.byContradiction
  intro out
  have a := packed (List.nodup_cons.mpr ⟨out,clean⟩) (ys := ys)
    (by intro z mz; rcases List.mem_cons.mp mz with rfl|h; exact m; exact cover h)
  rw [List.length_cons] at a
  omega

def bounded (skipRoot : I → List R) (m : Nat) := ∀ i, (skipRoot i).length ≤ m
def safe (skipRoot : I → List R) (t : Nat) := robust (fun i r => r ∈ skipRoot i) t

theorem mandatory {skipRoot : I → List R} (size : bounded skipRoot (t+t)) (valid : safe skipRoot t)
    (clean : xs.Nodup) (full : xs.length = t+t) :
    ∃ i, xs ⊆ skipRoot i ∧ skipRoot i ⊆ xs := by
  obtain ⟨i,h⟩ := (bypass_iff _ _).mp valid xs (Nat.le_of_eq full)
  exact ⟨i,h,saturate clean h (by rw [full]; exact size i)⟩

theorem overlap {skipRoot : I → List R} (size : bounded skipRoot (t+t))
    (clean : xs.Nodup) (many : t+t+(t+t) < xs.length) (i j : I) :
    ∃ r, r ∈ xs ∧ r ∉ skipRoot i ∧ r ∉ skipRoot j := by
  classical
  apply Classical.byContradiction
  intro no
  have incl : xs ⊆ skipRoot i ++ skipRoot j := by
    intro r m
    by_cases a : r ∈ skipRoot i
    · exact List.mem_append.mpr (.inl a)
    exact List.mem_append.mpr (.inr (Classical.byContradiction fun b => no ⟨r,m,a,b⟩))
  have v := packed clean incl
  rw [List.length_append] at v
  have := size i
  have := size j
  omega

abbrev Check (R : Type) (t : Nat) := {xs : List R // xs.length ≤ t+t}

theorem family (R : Type) (t : Nat) : safe (fun i : Check R t => i.val) t :=
  (bypass_iff _ _).mpr fun ds le => ⟨⟨ds,le⟩,fun _ m => m⟩

theorem shared_yet_exact (t : Nat) (clean : xs.Nodup) (large : 4*t < xs.length) :
    ∃ (I : Type) (skipRoot : I → List R), safe skipRoot t ∧
      ∀ i j, ∃ r, r ∈ xs ∧ r ∉ skipRoot i ∧ r ∉ skipRoot j :=
  ⟨_,_,family R t,overlap (t := t) (fun i => i.property) clean (by omega)⟩

end Delegation.Provenance
