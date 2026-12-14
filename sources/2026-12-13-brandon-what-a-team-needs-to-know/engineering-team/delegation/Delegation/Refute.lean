import Delegation.Split

/-! Dual witness for histograms unable to meet the release objective
even under their *best* possible alignment. -/
namespace Delegation.Matching

def early (xs : List Nat) (t : Nat) := xs.countP (fun u => decide (u < t))

theorem early_mono (xs : List Nat) {a b : Nat} (le : a ≤ b) : early xs a ≤ early xs b := by
  unfold early
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons]
    simp only [decide_eq_true_eq]
    split <;> split <;> omega

theorem earlier_small (xs : List Nat) (x : Nat) : earlier smallFirst x xs = early xs x := by
  unfold earlier early
  apply List.Perm.countP_congr (.refl xs)
  intro y _
  simp [smallFirst,← decide_not]

theorem accounting (ps : List (Nat × Nat)) (d : Nat) :
    ps.countP (Accepts (slow d)) + ps.countP (Accepts (ontime d)) = ps.length := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    simp only [Accepts,slow,ontime,decide_eq_true_eq]
    split <;> split <;> omega

def Obstruction (xs ys : List Nat) (d z a : Nat) :=
  a ≤ d+1 ∧ early xs a + early ys (d+1-a) < xs.length-z

instance (xs ys : List Nat) (d z a : Nat) : Decidable (Obstruction xs ys d z a) := by
  unfold Obstruction
  infer_instance

def Impossible (xs ys : List Nat) (d z : Nat) :=
  ∀ ps, Pairing xs ys ps → z < ps.countP (Accepts (slow d))

theorem obstruction_sound {xs ys : List Nat} {d z a : Nat} (ok : Obstruction xs ys d z a) :
    Impossible xs ys d z := by
  intro ps pair
  have sum : ontime d a (d+1-a) = false := by
    have := ok.1
    simp [ontime]; omega
  have le := cut_bound (ontime_closed d) ps _ _ sum
  rw [earlier_perm pair.1,earlier_perm pair.2,earlier_small,earlier_small] at le
  have len := pair.1.length_eq
  rw [List.length_map] at len
  have := accounting ps d
  unfold Obstruction at ok
  omega

theorem no_obstruction_room {xs ys : List Nat} {d z : Nat}
    (no : ¬ ∃ a, Obstruction xs ys d z a) :
    Room smallFirst smallFirst (ontime d) xs ys (xs.length-z) := by
  intro x y h
  simp [ontime] at h
  rw [earlier_small,earlier_small]
  let a := min x (d+1)
  have left := early_mono xs (show a ≤ x by unfold a; omega)
  have right := early_mono ys (show d+1-a ≤ y by unfold a; omega)
  apply Nat.le_of_not_lt
  intro small
  exact no ⟨a,by unfold Obstruction; exact ⟨by unfold a; omega,by omega⟩⟩

theorem favorable_pair {xs ys : List Nat} (len : xs.length = ys.length) {d z : Nat}
    (no : ¬ ∃ a, Obstruction xs ys d z a) :
    let ps := exchange smallFirst smallFirst (xs.length-z) xs ys
    Pairing xs ys ps ∧ ps.countP (Accepts (slow d)) ≤ z := by
  intro ps
  have pair : Pairing xs ys ps := exchange_perm _ _ _ len
  have high : xs.length-z ≤ ps.countP (Accepts (ontime d)) :=
    enough len (Nat.sub_le _ _) (no_obstruction_room no)
  have size := pair.1.length_eq
  rw [List.length_map] at size
  have := accounting ps d
  exact ⟨pair,by omega⟩

theorem obstruction_complete {xs ys : List Nat} (len : xs.length = ys.length) (d z : Nat) :
    Impossible xs ys d z ↔ ∃ a, Obstruction xs ys d z a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have pair := favorable_pair len (d := d) (z := z) no
    exact Nat.not_lt_of_le pair.2 (h _ pair.1)
  · rintro ⟨a,ok⟩
    exact obstruction_sound ok

theorem round_up (xs : List Nat) (a u : Nat) (hu : a ≤ u) :
    ∃ t, t ∈ u::xs ∧ a ≤ t ∧ t ≤ u ∧ early xs t = early xs a := by
  induction xs with
  | nil => exact ⟨u,List.mem_cons_self,hu,Nat.le_refl _,rfl⟩
  | cons x xs ih =>
    obtain ⟨t,mem,le,ub,eq⟩ := ih
    have incl : t ∈ u::x::xs := by simp at mem ⊢; exact mem.imp_right Or.inr
    by_cases l : a ≤ x ∧ x < t
    · have between : early xs x = early xs a := Nat.le_antisymm
        (Nat.le_trans (early_mono xs (Nat.le_of_lt l.2)) (Nat.le_of_eq eq)) (early_mono xs l.1)
      refine ⟨x,by simp,l.1,by omega,?_⟩
      unfold early at *
      rw [List.countP_cons,List.countP_cons,between]
      simp [Nat.not_lt.mpr l.1]
    · refine ⟨t,incl,le,ub,?_⟩
      unfold early at *
      rw [List.countP_cons,List.countP_cons,eq]
      simp only [decide_eq_true_eq]; split <;> split <;> omega

def refute (xs ys : List Nat) (d z : Nat) :=
  ((d+1)::xs).find? (fun a => decide (Obstruction xs ys d z a))

theorem refute_ok {xs ys : List Nat} {d z t : Nat}
    (out : refute xs ys d z = some t) : Obstruction xs ys d z t := by
  unfold refute at out
  have h := List.find?_some out
  exact of_decide_eq_true h

theorem refute_none (xs ys : List Nat) (d z : Nat) :
    refute xs ys d z = none ↔ ¬ ∃ t, Obstruction xs ys d z t := by
  constructor
  · intro no
    rintro ⟨a,da,yes⟩
    obtain ⟨t,mem,le,ub,equal⟩ := round_up xs a (d+1) da
    have bound := early_mono ys (show d+1-t ≤ d+1-a by omega)
    have ok : Obstruction xs ys d z t := by unfold Obstruction; omega
    have falsehood := List.find?_eq_none.mp no t mem
    simp [ok] at falsehood
  · intro no
    cases h : refute xs ys d z with
    | none => rfl
    | some t => exact (no ⟨t,refute_ok h⟩).elim

end Delegation.Matching
