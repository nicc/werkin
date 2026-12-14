import Delegation.Score

/-!
A finite Pareto frontier. Keep one concrete witness per undominated
vector. Witnesses can be functions. They need no decidable equality.
-/
namespace Delegation.Pareto

abbrev Cost (k : Nat) := Fin k → Nat
abbrev Row (k : Nat) (X : Type) := Cost k × X
abbrev Goal (k : Nat) (X : Type) := Row k X → Prop

variable {k : Nat} {X : Type}

def Le (v w : Cost k) := ∀ i, v i ≤ w i

instance decLe (v w : Cost k) : Decidable (Le v w) :=
  inferInstanceAs (Decidable (∀ i, v i ≤ w i))

theorem reflexive (v : Cost k) : Le v v := fun _ => Nat.le_refl _

theorem transitive {u v w : Cost k} (uv : Le u v) (vw : Le v w) :
    Le u w := fun i => Nat.le_trans (uv i) (vw i)

theorem antisymm {u v : Cost k} (uv : Le u v) (vu : Le v u) : u = v :=
  funext fun i => Nat.le_antisymm (uv i) (vu i)

def Sparse (xs : List (Row k X)) :=
  xs.Pairwise fun x y => ¬Le x.1 y.1 ∧ ¬Le y.1 x.1

structure Frontier (G : Goal k X) (xs : List (Row k X)) : Prop where
  sound : ∀ x, x ∈ xs → G x
  covers : ∀ y, G y → ∃ x, x ∈ xs ∧ Le x.1 y.1
  sparse : Sparse xs

def put (x : Row k X) (xs : List (Row k X)) :=
  if xs.any (fun y => decide (Le y.1 x.1)) then xs
  else x :: xs.filter (fun y => decide (¬Le x.1 y.1))

def trim : List (Row k X) → List (Row k X)
  | [] => []
  | x::xs => put x (trim xs)

variable {x y z : Row k X} {xs : List (Row k X)} {G : Goal k X}

theorem inserted (mem : y ∈ put x xs) : y = x ∨ y ∈ xs := by
  rw [put] at mem
  split at mem
  · exact .inr mem
  · rcases List.mem_cons.mp mem with eq|e
    · exact .inl eq
    · exact .inr (List.mem_filter.mp e).1

theorem preserved (h : Sparse xs) : Sparse (put x xs) := by
  rw [put]
  split
  · exact h
  · rename_i fresh
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.Pairwise.filter _ h⟩
    intro y mem
    obtain ⟨present,nd⟩ := List.mem_filter.mp mem
    exact ⟨of_decide_eq_true nd,fun le =>
      fresh (List.any_eq_true.mpr ⟨y,present,decide_eq_true le⟩)⟩

theorem covered (mem : y = x ∨ y ∈ xs) : ∃ z, z ∈ put x xs ∧ Le z.1 y.1 := by
  rw [put]
  split
  · rename_i old
    rcases mem with rfl|m
    · obtain ⟨z,present,le⟩ := List.any_eq_true.mp old
      exact ⟨z,present,of_decide_eq_true le⟩
    · exact ⟨y,m,reflexive _⟩
  · by_cases le : Le x.1 y.1
    · exact ⟨x,List.mem_cons_self,le⟩
    · have present := mem.resolve_left (fun eq => le (eq ▸ reflexive _))
      exact ⟨y,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨present,decide_eq_true le⟩),reflexive _⟩

theorem faithful (xs : List (Row k X)) : Frontier (· ∈ xs) (trim xs) := by
  induction xs with
  | nil => exact ⟨fun _ h => h,fun _ h => ⟨_,h,reflexive _⟩,List.Pairwise.nil⟩
  | cons x xs ih =>
    rw [trim]
    refine ⟨?_,?_,preserved ih.sparse⟩
    · intro z mem
      rcases inserted mem with rfl|tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.sound _ tail)
    · intro y mem
      rcases List.mem_cons.mp mem with eq|old
      · exact covered (.inl eq)
      · obtain ⟨w,present,le⟩ := ih.covers _ old
        obtain ⟨z,inList,better⟩ := covered (x := x) (y := w) (.inr present)
        exact ⟨z,inList,transitive better le⟩

theorem exact_trim (sound : ∀ x, x ∈ xs → G x)
    (cover : ∀ y, G y → ∃ x, x ∈ xs ∧ Le x.1 y.1) : Frontier G (trim xs) := by
  refine ⟨fun x mem => sound x ((faithful xs).sound _ mem),?_,(faithful xs).sparse⟩
  intro y valid
  obtain ⟨z,present,le⟩ := cover _ valid
  obtain ⟨x,kept,better⟩ := (faithful xs).covers z present
  exact ⟨x,kept,transitive better le⟩

theorem unique (sp : Sparse xs) (hx : x ∈ xs) (hy : y ∈ xs) (le : Le x.1 y.1) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp sp
    rcases List.mem_cons.mp hx with h|h <;> rcases List.mem_cons.mp hy with m|m
    · exact h.trans m.symm
    · exact ((apart _ m).1 (h ▸ le)).elim
    · exact ((apart _ h).2 (m ▸ le)).elim
    · exact ih tail h m

def Efficient (G : Goal k X) (v : Cost k) :=
  (∃ x, G (v,x)) ∧ ∀ z, G z → Le z.1 v → z.1 = v

theorem exact_values (front : Frontier G xs) (v : Cost k) :
    Efficient G v ↔ ∃ x, (v,x) ∈ xs := by
  constructor
  · rintro ⟨⟨x,h⟩,best⟩
    obtain ⟨⟨w,z⟩,mem,le⟩ := front.covers _ h
    have e : w = v := best _ (front.sound _ mem) le
    exact ⟨z,e ▸ mem⟩
  · rintro ⟨x,mem⟩
    refine ⟨⟨x,front.sound _ mem⟩,?_⟩
    intro z valid le
    obtain ⟨y,haveY,low⟩ := front.covers z valid
    have eq := unique front.sparse haveY mem (transitive low le)
    subst y
    exact antisymm le low

theorem budget (front : Frontier G xs) (cap : Cost k) :
    (∃ y, G y ∧ Le y.1 cap) ↔ ∃ x, x ∈ xs ∧ Le x.1 cap := by
  constructor
  · rintro ⟨y,ok,under⟩
    obtain ⟨x,mem,le⟩ := front.covers y ok
    exact ⟨x,mem,transitive le under⟩
  · exact fun ⟨x,h,le⟩ => ⟨x,front.sound _ h,le⟩

end Delegation.Pareto
