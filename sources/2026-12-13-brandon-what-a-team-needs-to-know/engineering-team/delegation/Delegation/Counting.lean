import Std

/-! Small counting facts used for capacity and budget proofs. -/
namespace Delegation.Counting
variable {X : Type}

theorem split_length (f : X → Bool) (xs : List X) :
    (xs.filter (fun x => !f x)).length + (xs.filter f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons]
    cases h : f x <;> simp <;> omega

theorem same_label {xs : List X} {Y : Type} (y : Y)
    (h : xs.Pairwise (fun _ _ => y ≠ y)) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons u ys => exact ((List.pairwise_cons.mp h).1 u List.mem_cons_self rfl).elim

theorem two_mono {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    by_cases eq : i = j + 1
    · simp [eq]
    · have le := ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem two_reflect {i j : Nat} (h : 2^i ≤ 2^j) : i ≤ j := by
  apply Classical.byContradiction
  intro bigger
  have le := two_mono (i := j+1) (j := i) (by omega)
  have pos := Nat.two_pow_pos j
  rw [Nat.pow_succ] at le
  omega

theorem all_fin {n : Nat} (k : Fin n) : k ∈ List.finRange n := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [List.finRange_succ]
    refine Fin.cases (by simp) ?_ k
    intro i
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,ih i,rfl⟩)

theorem distinct_fin (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero =>
    have e : List.finRange 0 = [] := by rfl
    simp [e]
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
      exact Fin.succ_ne_zero i eq
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {a b} ne eq => ne (Fin.succ_inj.mp eq)) ih

theorem pair_ne_bound {n : Nat} {xs : List (Fin n)} (uniq : xs.Nodup) : xs.length ≤ n := by
  induction n with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => exact Fin.elim0 x
  | succ n ih =>
    let hi : Fin (n+1) → Bool := fun k => decide (k.val > 0)
    let rest := xs.filter hi
    have hR : rest.Nodup := List.Pairwise.filter _ uniq
    have lt (i : Fin (n+1)) (m : i ∈ rest) : 0 < i.val :=
      of_decide_eq_true (List.mem_filter.mp m).2
    let down : (i : Fin (n+1)) → i ∈ rest → Fin n :=
      fun i m => ⟨i.val-1, by have := lt i m; omega⟩
    let ys := rest.attach.map fun i => down i.val i.property
    have hr : ys.Nodup := by
      apply List.pairwise_map.mpr
      have dup : rest.attach.Pairwise (fun a b => a.val ≠ b.val) := by
        apply (List.pairwise_map (f := Subtype.val) (R := (· ≠ ·))).mp
        simpa using hR
      apply dup.imp
      intro a b h eq
      have eval := congrArg Fin.val eq
      change a.val.val - 1 = b.val.val - 1 at eval
      have := lt a.val a.property
      have := lt b.val b.property
      exact h (Fin.ext (by omega))
    have len := ih hr
    simp [ys] at len
    have low : (xs.filter (fun k => !hi k)).length ≤ 1 := by
      apply same_label true
      apply (List.Pairwise.filter _ uniq).imp_of_mem
      intro a b ma mb ne _
      simp [hi] at ma mb
      exact ne (Fin.ext (by omega))
    have := split_length hi xs
    change (xs.filter fun x => !hi x).length + rest.length = _ at this
    omega

end Delegation.Counting
