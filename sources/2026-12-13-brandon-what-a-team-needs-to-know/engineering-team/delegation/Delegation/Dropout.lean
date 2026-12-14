import Delegation.Pulse

/-!
Even allowing a single lost marker over the entire lifetime restores
the full counter lower bound. The clock-free reader must still produce
the correct action on the missing-marker step.
-/
namespace Delegation.Pulse
open Beacon

def skip (n t : Nat) := signal n t && decide (t ≠ n+1)

def UpToOne (n : Nat) (bits : Nat → Bool) :=
  (∀ t, bits t = true → signal n t = true) ∧
  ∀ i j, bits i ≠ signal n i → bits j ≠ signal n j → i = j

theorem missed (n : Nat) : UpToOne n (skip n) := by
  constructor
  · intro t h
    exact (Bool.and_eq_true_iff.mp h).1
  · have atMost (i : Nat) (h : skip n i ≠ signal n i) : i = n+1 := by
      by_cases e : i = n+1
      · exact e
      · simp [skip,e] at h
    exact fun i j left right => (atMost i left).trans (atMost j right).symm

theorem quiet {n i : Nat} (bound : i ≤ n+n) : skip n (1+i) = false := by
  by_cases e : 1+i = n+1
  · simp [skip,e]
  have notAligned : (1+i) % (n+1) ≠ 0 := by
    by_cases small : 1+i < n+1
    · rw [Nat.mod_eq_of_lt small]; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  simp [skip,signal,notAligned]

theorem hit {n q t : Nat} (hq : q ≤ n) (bound : t ≤ n+n+1) :
    t % (n+1) = q ↔ t = q ∨ t = q+(n+1) := by
  by_cases small : t < n+1
  · rw [Nat.mod_eq_of_lt small]; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem erased {n q : Nat} (hq : q ≤ n) {M : Type} {a : Reader M} {s : M}
    (ok : CorrectOn n q a s (skip n)) {i j : Nat} (lt : i < j) (le : j ≤ n) :
    silent a (memory a s (skip n) 1) i ≠ silent a (memory a s (skip n) 1) j := by
  have atTime (h : Nat) (hi : h ≤ n+n) :
      a.emit (silent a (memory a s (skip n) 1) h) false = decide (1+h = q ∨ 1+h = q+(n+1)) := by
    have e := ok (1+h)
    rw [quiet hi,silence _ _ _ _ _ (fun z hz => quiet (by omega))] at e
    simpa only [hit hq (by omega : 1+h ≤ n+n+1)] using e
  intro eq
  let d := if j < q then q-(1+j) else q+n-j
  have right : 1+(j+d) = q ∨ 1+(j+d) = q+(n+1) := by unfold d; split <;> omega
  have wrong : ¬(1+(i+d) = q ∨ 1+(i+d) = q+(n+1)) := by omega
  have result := atTime (j+d) (by omega)
  rw [← same_future eq d,atTime _ (by omega),decide_eq_false wrong,decide_eq_true right] at result
  contradiction

theorem full {n q m : Nat} (hq : q ≤ n) {a : Reader (Fin m)} {s : Fin m}
    (ok : CorrectOn n q a s (skip n)) : n+1 ≤ m := by
  let f := fun i : Fin (n+1) => silent a (memory a s (skip n) 1) i.val
  have clean : ((List.finRange (n+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (Counting.distinct_fin _).imp
    intro i j ne e
    by_cases lt : i.val < j.val
    · exact erased hq ok lt (by omega) e
    · exact erased hq ok (by omega : j.val < i.val) (by omega) e.symm
  have := Counting.pair_ne_bound clean
  rwa [List.length_map,List.length_finRange] at this

def clock {n m : Nat} (fits : n+1 ≤ m) (q : Nat) : Reader (Fin m) where
  emit s _ := decide (s.val = q)
  move s _ := ⟨(s.val+1)%(n+1),Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) fits⟩

theorem counts {n m : Nat} (fits : n+1 ≤ m) (q : Nat) (bits : Nat → Bool) :
    CorrectOn n q (clock fits q) ⟨0,by omega⟩ bits := by
  have align (t : Nat) : (memory (clock fits q) ⟨0,by omega⟩ bits t).val = t%(n+1) := by
    induction t with
    | zero => exact (Nat.zero_mod _).symm
    | succ t ih =>
      change ((memory (clock fits q) ⟨0,by omega⟩ bits t).val + 1) % (n+1) = _
      rw [ih,Nat.mod_add_mod]
  intro t
  dsimp only [clock]
  exact congrArg (fun i => decide (i=q)) (align t)

theorem robust {n q : Nat} (hq : q ≤ n) (m : Nat) :
    (∃ a : Reader (Fin m), ∃ s, ∀ bits, UpToOne n bits → CorrectOn n q a s bits) ↔
      n+1 ≤ m := by
  constructor
  · rintro ⟨a,s,all⟩
    exact full hq (all _ (missed _))
  · intro fits
    exact ⟨clock fits q,⟨0,by omega⟩,fun bits _ => counts fits _ bits⟩

end Delegation.Pulse
