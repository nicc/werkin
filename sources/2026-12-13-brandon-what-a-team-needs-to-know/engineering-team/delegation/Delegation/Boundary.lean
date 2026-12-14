import Delegation.Placement

/-!
Choose both number and placement of durable boundaries, under an
installation price and a cap on the number of blocks. A local optimum
against every single cut or merge need not solve the global problem.
-/
namespace Delegation.Isolate
open Rounds

def charge (fee : Nat) (ns : List Nat) := load ns + fee * (ns.length-1)

def layout (n maxBlocks : Nat) (ns : List Nat) :=
  ns.sum = n ∧ ns.length ≤ maxBlocks ∧ ∀ x, x ∈ ns → 0 < x

def offers (n cap fee : Nat) : List (Nat × List Nat) :=
  if n = 0 then [(0,[])] else
    (List.range (min cap n)).map fun i =>
      let bs := balanced (i+1) n
      (charge fee bs,bs)

def install (n cap fee : Nat) := Score.best (offers n cap fee)

theorem sound_offer {n cap fee v : Nat} {xs : List Nat} (found : (v,xs) ∈ offers n cap fee) :
    layout n cap xs ∧ v = charge fee xs := by
  by_cases zero : n = 0
  · simp [offers,zero] at found
    obtain ⟨rfl,rfl⟩ := found
    simp [zero,layout,charge,load]
  rw [offers,if_neg zero] at found
  obtain ⟨i,mem,e⟩ := List.mem_map.mp found
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have bound := List.mem_range.mp mem
  have pos := Nat.zero_lt_succ i
  refine ⟨⟨balanced_sum n pos,by rw [balanced_length _ pos]; omega,?_⟩,rfl⟩
  intro x hx
  have options := choices (i+1) n x hx
  have enough : 0 < n / (i+1) := Nat.div_pos (by omega) pos
  omega

theorem nonempty_total {xs : List Nat} (positive : ∀ x, x ∈ xs → 0 < x) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have pos := positive x List.mem_cons_self
    have le := ih (fun i hi => positive i (List.mem_cons_of_mem _ hi))
    rw [List.length_cons,List.sum_cons]
    omega

theorem better {n cap : Nat} (fee : Nat) {xs : List Nat} (ok : layout n cap xs) :
    ∃ v ys, (v,ys) ∈ offers n cap fee ∧ v ≤ charge fee xs := by
  obtain ⟨sum,size,positive⟩ := ok
  by_cases zero : n = 0
  · exact ⟨0,[],by simp [offers,zero],Nat.zero_le _⟩
  have bound := nonempty_total positive
  have pos : 0 < xs.length := by
    cases xs with
    | nil => exact (zero sum.symm).elim
    | cons => simp
  let k := xs.length
  have member : k-1 ∈ List.range (min cap n) := List.mem_range.mpr (by unfold k; omega)
  refine ⟨charge fee (balanced k n),balanced k n,?_,?_⟩
  · rw [offers,if_neg zero]
    exact List.mem_map.mpr ⟨k-1,member,by rw [Nat.sub_add_cancel pos]⟩
  · have low := (fixed_optimum pos rfl sum).1
    exact (show charge fee (balanced k n) ≤ charge fee xs by
      unfold charge k
      rw [balanced_length _ pos]
      exact Nat.add_le_add_right low _)

theorem global {n cap fee v : Nat} {xs : List Nat}
    (found : install n cap fee = some (v,xs)) :
    layout n cap xs ∧ v = charge fee xs ∧ Schedulable xs (load xs) ∧
    ∀ ys, layout n cap ys → ∀ d, Schedulable ys d → v ≤ d + fee * (ys.length-1) := by
  have ⟨member,least⟩ := Score.best_spec found
  obtain ⟨ok,eq⟩ := sound_offer member
  refine ⟨ok,eq,(checkpoint_law _ _).mpr (Nat.le_refl _),?_⟩
  intro ys feasible d time
  obtain ⟨u,z,hit,le⟩ := better fee feasible
  exact Nat.le_trans (least _ hit)
    (Nat.le_trans le (Nat.add_le_add_right ((checkpoint_law _ _).mp time) _))

theorem exists_layout (n cap fee : Nat) (can : n = 0 ∨ 0 < cap) :
    ∃ v xs, install n cap fee = some (v,xs) := by
  have witness : ∃ xs, layout n cap xs := by
    by_cases empty : n = 0
    · exact ⟨[],by simp [layout,empty]⟩
    · exact ⟨[n],by simp [layout]; omega⟩
  obtain ⟨xs,ok⟩ := witness
  obtain ⟨v,ys,mem,_⟩ := better fee ok
  obtain ⟨⟨u,z⟩,win,_⟩ := Score.best_le mem
  exact ⟨u,z,win⟩

/-- Four groups of five. Any cut within one group is too expensive.
Any merge across neighboring groups creates excess rework. At a fixed
count of four no rearrangement can improve it either. -/
theorem locally_stable :
    (∀ a b, a + b = 5 → work 5 ≤ work a + work b + 35) ∧
    work 5 + work 5 + 35 < work (5+5) ∧
    (∀ ys : List Nat, ys.length = 4 → ys.sum = 20 → load [5,5,5,5] ≤ load ys) ∧
    charge 35 [5,5,5,5] = 229 := by
  refine ⟨?_,by decide,?_,by decide⟩
  · intro a b sum
    have bound := (fixed_optimum (xs := [a,b]) (k := 2) (n := 5) (by decide)
      rfl (by simpa using sum)).1
    have val : load (balanced 2 5) = 10 := by decide
    have eq : load [a,b] = work a + work b := by simp [load]
    have five : work 5 = 31 := by decide
    omega
  · exact fun ys len total => (fixed_optimum (by decide : 0 < 4) len total).1

theorem cheaper : install 20 20 35 = some (215,[4,4,4,4,4]) := by decide

theorem minimum_twenty {xs : List Nat} (ok : layout 20 20 xs) {d : Nat}
    (scheduled : Schedulable xs d) : 215 ≤ d + 35*(xs.length - 1) :=
  (global cheaper).2.2.2 _ ok _ scheduled

end Delegation.Isolate
