import Delegation.ThresholdCut

/-!
Every supported set occurs at zero or an individual check's first
threshold. No exhaustive search over subsets, durations or budgets
is needed. Zero charges and ties are covered.
-/
namespace Delegation.Completion
open Load Subset

variable {X : Type} (g : Suite X) (v : Mask X)
variable {ws xs : List X} {u : X → Nat} {i j : X}

def tick (u : X → Nat) (i : X) :=
  if u i ≤ diagonal g i then 0 else
    (u i - diagonal g i - 1)/(2*g.scale*g.time i) + 1

theorem switch {p q : Nat} (le : q ≤ p) (u : X → Nat) (i : X)
    (latest : tick g u i ≤ p → tick g u i ≤ q) :
    u i ≤ support g p i ↔ u i ≤ support g q i := by
  have mono := Nat.mul_le_mul_left (2 * g.scale * g.time i) le
  unfold support fee
  refine ⟨?_,by omega⟩
  intro yes
  by_cases low : u i ≤ diagonal g i
  · omega
  by_cases nil : 2*g.scale*g.time i = 0
  · simp [nil] at yes; contradiction
  have pos : 0 < 2*g.scale*g.time i := Nat.pos_of_ne_zero nil
  rw [Nat.mul_comm (2*g.scale*g.time i)] at yes ⊢
  rw [tick,if_neg low] at latest
  have h := (Nat.div_lt_iff_lt_mul pos).mp (latest ((Nat.div_lt_iff_lt_mul pos).mpr (by omega)))
  omega

theorem prior (ps : List Nat) (p : Nat) : ∃ q, q ∈ 0::ps ∧ q ≤ p ∧
    ∀ i, i ∈ ps → i ≤ p → i ≤ q := by
  induction ps with
  | nil => exact ⟨0,List.mem_cons_self,Nat.zero_le _,by simp⟩
  | cons r rs ih =>
    obtain ⟨q,mem,le,good⟩ := ih
    by_cases win : q < r ∧ r ≤ p
    · refine ⟨r,by simp,win.2,?_⟩
      intro i hi small
      rcases List.mem_cons.mp hi with eq|sub
      · omega
      · have := good i sub small; omega
    · refine ⟨q,by simpa using (show q = 0 ∨ q = r ∨ q ∈ rs from by
        simpa using (List.mem_cons.mp mem).imp_right (Or.inr (a := q = r))),le,?_⟩
      intro i hi small
      rcases List.mem_cons.mp hi with eq|sub
      · omega
      · exact good i sub small

def shortlist (ws : List X) (u : X → Nat) :=
  (0::ws.map (tick g u)).map (group g v ws u)

theorem count (ws : List X) (u : X → Nat) :
    (shortlist g v ws u).length = ws.length + 1 := by simp [shortlist]

theorem listed (ws : List X) (u : X → Nat) (p : Nat) :
    group g v ws u p ∈ shortlist g v ws u := by
  obtain ⟨q,member,le,best⟩ := prior (ws.map (tick g u)) p
  refine List.mem_map.mpr ⟨q,member,?_⟩
  apply List.filter_congr
  intro i hi
  have e := switch g le u i (best _ (List.mem_map.mpr ⟨_,hi,rfl⟩))
  simp [accept,e]

theorem good_group (clean : ws.Nodup) (consistent : ∀ a, a ∈ ws → v.must a → v.skip a = false)
    (mem : xs ∈ shortlist g v ws u) : Eligible v ws xs := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  exact allowed _ _ clean consistent _ _

def free (A : Type) : Mask A := ⟨fun _ => false,fun _ => false⟩

def violation (ws : List X) (u : X → Nat) :=
  (shortlist g (free X) ws u).find? (fun xs => decide (total xs u < need g xs))

theorem evidence (clean : ws.Nodup) (bad : violation g ws u = some xs) :
    Part xs ws ∧ total xs u < need g xs := by
  have h := List.mem_of_find?_eq_some bad
  have k := List.find?_some bad
  exact ⟨(good_group g _ clean (by simp [free]) h).1,by simpa using k⟩

variable [DecidableEq X]

theorem screen (clean : ws.Nodup) : violation g ws u = none ↔ Legal g ws u := by
  constructor
  · intro none xs part
    have valid : Eligible (free X) ws xs := ⟨part,by simp [free]⟩
    have imp := improve g (free X) clean valid u
    have mem := listed g (free X) ws u (duration g xs)
    have le := List.find?_eq_none.mp none _ mem
    simp at le
    dsimp at imp
    omega
  · intro ok
    apply List.find?_eq_none.mpr
    intro ys h
    have spec := good_group g (free X) clean (by simp [free]) h
    simp [Nat.not_lt_of_ge (ok ys spec.1)]

end Delegation.Completion
