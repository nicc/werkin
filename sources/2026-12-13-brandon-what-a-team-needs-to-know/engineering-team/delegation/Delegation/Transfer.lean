import Delegation.OrderLaw

/-!
A capacity shift makes a proper group tight. Lower the budget of i and
raise that of j by exactly the least slack among groups containing i
but excluding j. On the way back, opposite displacements give a
mixture with precisely the original vector of allowances.
-/
namespace Delegation.Completion
open Load Subset

variable {X : Type} [DecidableEq X] (g : Suite X)
variable {ws xs ys : List X} {u : X → Nat} {i j : X} {d : Nat}

def spike (i : X) (d : Nat) (a : X) := if i = a then d else 0
def shift (u : X → Nat) (i j : X) (d : Nat) (a : X) :=
  u a - spike i d a + spike j d a

theorem spike_sum (clean : xs.Nodup) (i : X) (d : Nat) :
    total xs (spike i d) = if i ∈ xs then d else 0 := by
  split
  · rename_i mem; exact Sums.spike clean mem (fun _ => d)
  · rename_i miss
    have eq : total xs (spike i d) = total xs (fun _ => 0) := by
      apply Sums.congr
      intro a ma
      exact if_neg fun h : i = a => miss (h.symm ▸ ma)
    rw [eq,Sums.constant,Nat.mul_zero]

theorem shift_one (fits : d ≤ u i) (j a : X) :
    shift u i j d a + spike i d a = u a + spike j d a := by
  have h : spike i d a ≤ u a := by by_cases eq : i = a <;> simp [spike,eq] at * <;> omega
  unfold shift; omega

theorem shifted (clean : xs.Nodup) (fits : d ≤ u i) (j : X) :
    total xs (shift u i j d) + (if i ∈ xs then d else 0) =
    total xs u + (if j ∈ xs then d else 0) := by
  rw [← spike_sum clean,← spike_sum clean,← Sums.add,← Sums.add]
  exact Sums.congr fun a _ => shift_one fits j a

theorem reverse {e : Nat} (di : d ≤ u i) (ej : e ≤ u j) (a : X) :
    e*shift u i j d a + d*shift u j i e a = (e+d)*u a := by
  have l := congrArg (e * ·) (shift_one di j a)
  have r := congrArg (d * ·) (shift_one ej i a)
  simp only [Nat.mul_add] at l r
  have equal (x : X) : d*spike x e a = e*spike x d a := by
    by_cases eq : x = a <;> simp [spike,eq,Nat.mul_comm]
  rw [equal,equal] at r
  rw [Nat.add_mul]; omega

def gap (u : X → Nat) (xs : List X) := total xs u - need g xs

def candidates (ws : List X) (u : X → Nat) (i j : X) :=
  ((Experiment.subsets ws).filter (fun xs => decide (i ∈ xs ∧ j ∉ xs))).map
    (fun xs => (gap g u xs,xs))

def extreme (ws : List X) (u : X → Nat) (i j : X) :=
  (Score.best (candidates g ws u i j)).getD (0,[])

structure Cut (ws : List X) (u : X → Nat) (i j : X) (d : Nat) (xs : List X) : Prop where
  part : Part xs ws
  contains : i ∈ xs
  excludes : j ∉ xs
  value : d = gap g u xs
  least : ∀ ys, Part ys ws → i ∈ ys → j ∉ ys → d ≤ gap g u ys

theorem candidate (ok : ws.Nodup) (u : X → Nat) (sub : Part xs ws)
    (hi : i ∈ xs) (hj : j ∉ xs) :
    ∃ ys, (gap g u xs,ys) ∈ candidates g ws u i j := by
  obtain ⟨mem,perm⟩ := included ok sub
  have eq : gap g u (retain ws xs) = gap g u xs := by
    rw [gap,need_perm g perm,Sums.perm perm]; rfl
  have inGroup := perm.symm.subset hi
  have outGroup : j ∉ retain ws xs := fun h => hj (perm.subset h)
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,decide_eq_true ⟨inGroup,outGroup⟩⟩,
    Prod.ext eq rfl⟩⟩

theorem selected (ok : ws.Nodup) (u : X → Nat) (hi : i ∈ ws) (diff : i ≠ j) :
    Cut g ws u i j (extreme g ws u i j).1 (extreme g ws u i j).2 := by
  obtain ⟨_,existsOne⟩ := candidate g ok u (single hi) List.mem_cons_self (j := j)
    (by simp [Ne.symm diff])
  obtain ⟨⟨d,xs⟩,hit,_⟩ := Score.best_le existsOne
  obtain ⟨mem,least⟩ := Score.best_spec hit
  obtain ⟨ys,valid,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨member,cond⟩ := List.mem_filter.mp valid
  obtain ⟨here,there⟩ := of_decide_eq_true cond
  rw [extreme,hit,Option.getD_some]
  refine ⟨parts ok member,here,there,rfl,?_⟩
  intro as sub inc exc
  obtain ⟨_,h⟩ := candidate g ok u sub inc exc
  exact least _ h

omit [DecidableEq X] in
theorem fits (h : Cut g ws u i j d xs) : d ≤ u i := by
  have neq : i ≠ j := fun eq => h.excludes (eq ▸ h.contains)
  have bound := h.least _ (single (h.part.2 h.contains)) List.mem_cons_self (by simp [Ne.symm neq])
  simp [gap,total] at bound; omega

theorem still_legal (ok : Legal g ws u) (h : Cut g ws u i j d xs) :
    Legal g ws (shift u i j d) := by
  intro ys sub
  have eq := shifted sub.1 (fits g h) j
  have was := ok _ sub
  by_cases left : i ∈ ys
  · by_cases right : j ∈ ys
    · simp only [if_pos left,if_pos right] at eq; omega
    · have bound := h.least ys sub left right
      unfold gap at bound
      simp only [if_pos left,if_neg right] at eq; omega
  · rw [if_neg left] at eq; omega

theorem tight (ok : Legal g ws u) (h : Cut g ws u i j d xs) :
    total xs (shift u i j d) = need g xs := by
  have eq := shifted h.part.1 (fits g h) j
  rw [if_pos h.contains,if_neg h.excludes] at eq
  have val := h.value
  have le := ok _ h.part
  unfold gap at val; omega

end Delegation.Completion
