import Delegation.Pareto

/-!
Dickson's lemma for a finite control state with any fixed number of
natural-valued accounts. The argument uses subsequences of suffix minima.
-/
namespace Delegation.Dickson
open Pareto

theorem minimum (f : Nat → Nat) (start : Nat) :
    ∃ i, start ≤ i ∧ ∀ j, start ≤ j → f i ≤ f j := by
  have aux : ∀ v, (∃ i, start ≤ i ∧ f i ≤ v) →
      ∃ i, start ≤ i ∧ ∀ j, start ≤ j → f i ≤ f j := by
    intro v
    induction v with
    | zero =>
      rintro ⟨i,le,h⟩
      exact ⟨i,le,fun j _ => by omega⟩
    | succ v ih =>
      rintro ⟨i,le,h⟩
      by_cases existsSmall : ∃ j, start ≤ j ∧ f j ≤ v
      · exact ih existsSmall
      · exact ⟨i,le,fun j hj => Nat.le_of_not_gt (fun lt =>
          existsSmall ⟨j,hj,by omega⟩)⟩
  exact aux (f start) ⟨start,Nat.le_refl _,Nat.le_refl _⟩

def Increasing (s : Nat → Nat) := ∀ i j, i < j → s i < s j
def Ascending (s : Nat → Nat) := ∀ i j, i < j → s i ≤ s j

theorem steps (s : Nat → Nat) (next : ∀ i, s i < s (i+1)) : Increasing s := by
  intro i j lt
  obtain ⟨m,rfl⟩ := Nat.le.dest (Nat.succ_le_of_lt lt)
  induction m with
  | zero => exact next i
  | succ m ih => exact Nat.lt_trans (ih (by omega)) (next _)

theorem monotone_subsequence (f : Nat → Nat) :
    ∃ s, Increasing s ∧ Ascending (fun i => f (s i)) := by
  let pick := fun i => Classical.choose (minimum f i)
  have spec (i : Nat) : i ≤ pick i ∧ ∀ j, i ≤ j → f (pick i) ≤ f j :=
    Classical.choose_spec (minimum f i)
  let s : Nat → Nat := Nat.rec (pick 0) (fun _ x => pick (x+1))
  have inc : Increasing s := steps s fun i => (spec (s i+1)).1
  refine ⟨s,inc,?_⟩
  intro i j lt
  have le := inc i j lt
  cases i with
  | zero => exact (spec 0).2 _ (Nat.zero_le _)
  | succ i => exact (spec (s i+1)).2 _ (Nat.le_trans (spec (s i+1)).1 (Nat.le_of_lt le))

theorem extract {k : Nat} (v : Nat → Cost k) (m : Nat) :
    ∃ s, Increasing s ∧ ∀ a : Fin k, a.val < m → Ascending (fun j => v (s j) a) := by
  induction m with
  | zero => exact ⟨id,fun _ _ h => h,fun i e => by omega⟩
  | succ m ih =>
    obtain ⟨base,inc,ok⟩ := ih
    by_cases le : m < k
    · let last : Fin k := ⟨m,le⟩
      obtain ⟨s,si,ordered⟩ := monotone_subsequence (fun j => v (base j) last)
      refine ⟨base ∘ s,fun i j h => inc _ _ (si _ _ h),?_⟩
      intro a lt i j less
      by_cases before : a.val < m
      · exact ok a before _ _ (si _ _ less)
      · have eq : a = last := Fin.ext (show a.val = m by omega)
        subst a
        exact ordered _ _ less
    · exact ⟨base,inc,fun a _ => ok _ (by omega)⟩

structure Position (d k : Nat) where
  mode : Fin d
  balance : Cost k

variable {d k : Nat}

def Below (x y : Position d k) := x.mode = y.mode ∧ Le x.balance y.balance

instance decBelow (x y : Position d k) : Decidable (Below x y) :=
  inferInstanceAs (Decidable (x.mode = y.mode ∧ Le x.balance y.balance))

theorem good_pair (path : Nat → Position d k) :
    ∃ i j, i < j ∧ Below (path i) (path j) := by
  obtain ⟨s,inc,order⟩ := extract (fun i => (path i).balance) k
  let mode := fun n => (path (s n)).mode.val
  obtain ⟨u,strict,mono⟩ := monotone_subsequence mode
  obtain ⟨i,_,high⟩ := minimum (fun i => d - mode (u i)) 0
  have a := high (i+1) (Nat.zero_le _)
  have b := mono i (i+1) (by omega)
  have same : mode (u i) = mode (u (i+1)) := by
    have := (path (s (u (i+1)))).mode.isLt
    dsimp only [mode] at a b ⊢
    omega
  have lt := strict i (i+1) (by omega)
  exact ⟨_,_,inc _ _ lt,Fin.ext same,fun j => order j j.isLt _ _ lt⟩

end Delegation.Dickson
