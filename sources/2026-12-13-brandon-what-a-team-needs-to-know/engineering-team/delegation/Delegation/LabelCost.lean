import Delegation.Blink

/-!
Memory lower bound for unlabeled pulses. A sufficiently small worker
must revisit a state during a long silent interval. Its entire silent
continuation then remains silent. The countdown states, which must
eventually fire even under silence, must all be separate.
-/
namespace Delegation.Blink
open Notice Beacon

variable {M : Type} {a : Reader M} {s : M} {n r m : Nat}

theorem counting {f : Fin n → Fin m} (different : ∀ i j, i.val < j.val → f i ≠ f j) :
    ((List.finRange n).map f).Nodup := by
  apply List.pairwise_map.mpr
  apply (Counting.distinct_fin _).imp
  intro i j ne same
  by_cases lt : i.val < j.val
  · exact different i j lt same
  · exact different j i (by omega) same.symm

theorem repeats {a : Reader (Fin m)} {v : Fin m} (small : m < n+1) :
    ∃ i j, i < j ∧ j ≤ n ∧ silent a v i = silent a v j := by
  apply Classical.byContradiction
  intro no
  have distinct := counting (f := fun i : Fin (n+1) => silent a v i.val)
    (fun i j lt e => no ⟨i.val,j.val,lt,by omega,e⟩)
  have le := Counting.pair_ne_bound distinct
  rw [List.length_map,List.length_finRange] at le
  omega

theorem stays_quiet {a : Reader (Fin m)} {v : Fin m} (small : m < n+1)
    (quiet : ∀ i, i < n → a.emit (silent a v i) false = false) :
    ∀ i, a.emit (silent a v i) false = false := by
  obtain ⟨i,j,lt,le,same⟩ := repeats (a := a) (v := v) small
  have loop (t : Nat) : ∃ h, h < j ∧ silent a v t = silent a v h := by
    induction t with
    | zero => exact ⟨0,by omega,rfl⟩
    | succ t ih =>
      obtain ⟨h,hi,e⟩ := ih
      have eq := same_future e 1
      by_cases endCycle : h+1 = j
      · rw [endCycle] at eq
        exact ⟨i,lt,eq.trans same.symm⟩
      · exact ⟨h+1,by omega,eq⟩
  intro t
  obtain ⟨h,hi,e⟩ := loop t
  rw [e,quiet h (by omega)]

theorem separate {v : M} (quiet : ∀ i, a.emit (silent a v i) false = false)
    (ok : Works n r (blind a) s) (size : r ≤ n) {i j : Nat} (hi : i < r) :
    silent a (a.move s true) i ≠ silent a v j := by
  intro same
  have hit : a.emit (silent a (a.move s true) (i+(r-1-i))) false = true := by
    have h := (when_alone ok size (Nat.zero_le _)).2 (i+(r-1-i)) (by omega)
    rw [decide_eq_true (by omega)] at h
    exact h
  have e (t : Nat) :
      silent a (a.move s true) (i+t) = silent a v (j+t) := by
    induction t with
    | zero => exact same
    | succ t ih => exact congrArg (fun w => a.move w false) ih
  rw [e,quiet] at hit
  contradiction

theorem lower {a : Reader (Fin m)} {s : Fin m} (ok : Always n r (blind a) s) (size : r ≤ n) :
    min (n+1) (2*r+1) ≤ m := by
  by_cases large : n+1 ≤ m
  · omega
  obtain ⟨v,quiet,prior⟩ := stretch ok size
  have forever := stays_quiet (by omega) quiet
  let u := silent a v (n-r)
  let after := fun i : Fin r => silent a (a.move u true) i.val
  let before := fun i : Fin (r+1) => silent a u i.val
  have clean : ((List.finRange r).map after ++ (List.finRange (r+1)).map before).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨counting (fun i j lt => distinguish_after prior size lt j.isLt),
      counting (fun i j lt => distinguish_before prior size lt (by omega)),?_⟩
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    unfold before u
    rw [plus]
    exact separate forever prior size i.isLt
  have := Counting.pair_ne_bound clean
  rw [List.length_append,List.length_map,List.length_map,List.length_finRange,List.length_finRange] at this
  omega

end Delegation.Blink
