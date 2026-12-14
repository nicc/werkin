import Delegation.Matching

/-!
The local deadline split is complete for two serial services if the
evidence consists of two exact unpaired multisets of durations. This
does not assume that the true pairing has worst-case alignment.
-/
namespace Delegation.Matching

def largeFirst : Rank Nat where
  le x y := decide (y ≤ x)
  trans x y z hx hy := by simp at *; omega
  total x y := by simp; omega

def smallFirst : Rank Nat where
  le x y := decide (x ≤ y)
  trans x y z hx hy := by simp at *; omega
  total x y := by simp; omega

def slow (d x y : Nat) := decide (d < x+y)
def ontime (d x y : Nat) := decide (x+y ≤ d)

theorem slow_closed (d : Nat) : Closed largeFirst largeFirst (slow d) := by
  intro x y u v hu hv p
  simp [largeFirst,slow] at *
  omega

theorem ontime_closed (d : Nat) : Closed smallFirst smallFirst (ontime d) := by
  intro x y u v hu hv p
  simp [smallFirst,ontime] at *
  omega

def tail (xs : List Nat) (t : Nat) := xs.countP (fun u => decide (t < u))

theorem reduce_tail (xs : List Nat) {a b : Nat} (le : a ≤ b) : tail xs b ≤ tail xs a := by
  unfold tail
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons]
    simp only [decide_eq_true_eq]
    split <;> split <;> omega

theorem earlier_big (xs : List Nat) (x : Nat) : earlier largeFirst x xs = tail xs x := by
  unfold earlier tail
  apply List.Perm.countP_congr (.refl xs)
  intro y _
  simp [largeFirst,← decide_not]

def SerialCap (xs ys : List Nat) (d z : Nat) :=
  ∀ ps, Pairing xs ys ps → ps.countP (Accepts (slow d)) ≤ z

def Split (xs ys : List Nat) (d z a : Nat) :=
  a ≤ d ∧ tail xs a + tail ys (d-a) ≤ z

instance (xs ys : List Nat) (d z a : Nat) : Decidable (Split xs ys d z a) := by
  unfold Split
  infer_instance

theorem split_sound {xs ys : List Nat} {d z a : Nat} (ok : Split xs ys d z a) :
    SerialCap xs ys d z := by
  intro ps pair
  have sum : slow d a (d-a) = false := by
    have := ok.1
    simp [slow]; omega
  have le := cut_bound (slow_closed d) ps _ _ sum
  rw [earlier_perm pair.1,earlier_perm pair.2,earlier_big,earlier_big] at le
  exact Nat.le_trans le ok.2

theorem no_split_room {xs ys : List Nat} {d z : Nat}
    (no : ¬ ∃ a, Split xs ys d z a) :
    Room largeFirst largeFirst (slow d) xs ys (z+1) := by
  intro x y h
  simp [slow] at h
  rw [earlier_big,earlier_big]
  have loss := reduce_tail ys (show y ≤ d-x by omega)
  apply Nat.lt_of_not_ge
  intro small
  exact no ⟨x,by unfold Split; omega⟩

/-- If no local split works, a concrete pairing from the two sorted
histograms exceeds the global budget. -/
theorem adversarial_pair {xs ys : List Nat} (len : xs.length = ys.length)
    {d z : Nat} (risk : z < xs.length) (no : ¬ ∃ a, Split xs ys d z a) :
    let ps := exchange largeFirst largeFirst (z+1) xs ys
    Pairing xs ys ps ∧ z < ps.countP (Accepts (slow d)) :=
  ⟨exchange_perm _ _ _ len,enough len risk (no_split_room no)⟩

/-- Exact robust compositionality for two stages. -/
theorem split_complete {xs ys : List Nat} (len : xs.length = ys.length)
    (d z : Nat) (risk : z < xs.length) :
    SerialCap xs ys d z ↔ ∃ a, Split xs ys d z a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have pair := adversarial_pair len risk (d := d) no
    exact Nat.not_lt_of_le (h _ pair.1) pair.2
  · rintro ⟨a,ok⟩
    exact split_sound ok

/-- Round the first local deadline down to an observed duration or zero.
The other component gets all the freed slack. -/
theorem round_down (xs : List Nat) (a : Nat) :
    ∃ t, t ∈ 0::xs ∧ t ≤ a ∧ tail xs t = tail xs a := by
  induction xs with
  | nil => exact ⟨0,List.mem_cons_self,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    obtain ⟨t,mem,le,eq⟩ := ih
    have incl : t ∈ 0::x::xs := by simp at mem ⊢; exact mem.imp_right Or.inr
    by_cases l : t < x ∧ x ≤ a
    · have between : tail xs x = tail xs a := Nat.le_antisymm
        (Nat.le_trans (reduce_tail xs (Nat.le_of_lt l.1)) (Nat.le_of_eq eq)) (reduce_tail xs l.2)
      refine ⟨x,by simp,l.2,?_⟩
      unfold tail at *
      rw [List.countP_cons,List.countP_cons,between]
      simp [Nat.not_lt.mpr l.2]
    · refine ⟨t,incl,le,?_⟩
      unfold tail at *
      rw [List.countP_cons,List.countP_cons,eq]
      simp only [decide_eq_true_eq]; split <;> split <;> omega

def propose (xs ys : List Nat) (d z : Nat) :=
  (0::xs).find? (fun a => decide (Split xs ys d z a))

theorem propose_ok {xs ys : List Nat} {d z t : Nat}
    (out : propose xs ys d z = some t) : Split xs ys d z t :=
  by
    unfold propose at out
    have h := List.find?_some out
    exact of_decide_eq_true h

theorem propose_none (xs ys : List Nat) (d z : Nat) :
    propose xs ys d z = none ↔ ¬ ∃ t, Split xs ys d z t := by
  constructor
  · intro no
    rintro ⟨a,da,yes⟩
    obtain ⟨t,mem,le,equal⟩ := round_down xs a
    have bound := reduce_tail ys (show d-a ≤ d-t by omega)
    have ok : Split xs ys d z t := by unfold Split; omega
    have falsehood := List.find?_eq_none.mp no t mem
    simp [ok] at falsehood
  · intro no
    cases h : propose xs ys d z with
    | none => rfl
    | some t => exact (no ⟨t,propose_ok h⟩).elim

end Delegation.Matching
