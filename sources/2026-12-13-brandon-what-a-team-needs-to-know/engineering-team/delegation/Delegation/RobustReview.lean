import Delegation.NextPair

/-!
For n≥3 sources and one hidden error, when a check bypasses any
chosen pair of sources the optimal adaptive review uses exactly
n + floor(n/2) - 1 checks in the worst case.
-/
namespace Delegation.Elimination

inductive Plan where
  | answer : Bool → Plan
  | ask : Test → Plan → Plan → Plan

def depth : Plan → Nat
  | .answer _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

def Wins (source : Nat) (truth : Bool) : Plan → Prop
  | .answer a => a = truth
  | .ask q l r => ∀ a : Bool, (hits q source = true → a = truth) →
    if a then Wins source truth r else Wins source truth l

def Good (p : Pool) (s : Plan) := ∀ i a, Live p i a → Wins i a s

def solve : Nat → Pool → Plan
  | 0,p => .answer p.no.isEmpty
  | d+1,p => if cost p == 0 then .answer p.no.isEmpty else
      .ask (next p) (solve d (step p (next p) false)) (solve d (step p (next p) true))

variable {p : Pool} {s l r : Plan} {q : Test} {d : Nat}

theorem branch : Good p (.ask q l r) ↔ Good (step p q false) l ∧ Good (step p q true) r := by
  constructor
  · intro h
    constructor
    · intro i t m
      have a := update.mp m
      exact h i t a.1 false a.2
    · intro i t m
      have a := update.mp m
      exact h i t a.1 true a.2
  · rintro ⟨no,yes⟩ i t m
    rw [Wins]
    rintro (_|_) h
    · exact no i t (update.mpr ⟨m,h⟩)
    · exact yes i t (update.mpr ⟨m,h⟩)

theorem finished (z : cost p = 0) : Good p (.answer p.no.isEmpty) := by
  obtain h|h := (zero _ _ _).mp z
  · simp at h
    simp [Good,Live,Wins,h.1,h.2]
  · simp at h
    intro i t live
    cases t
    · simp [Live,h.1] at live
      exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem live)
    · simp [Live,h.1,h.2] at live

theorem must {v : Bool} (h : Good p (.answer v)) : cost p = 0 := by
  apply (zero _ _ _).mpr
  have stop (i : Nat) (a : Bool) (m : Live p i a) : v = a := h _ _ m
  have empty : p.both = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    exact Bool.false_ne_true ((stop i false (.inl m)).symm.trans (stop i true (.inl m)))
  cases e : v
  · have a : p.yes = [] := List.eq_nil_iff_forall_not_mem.mpr (fun i m =>
      Bool.false_ne_true (e.symm.trans (stop i true (.inr m))))
    simp [empty,a]
  · have a : p.no = [] := List.eq_nil_iff_forall_not_mem.mpr (fun i m =>
      Bool.false_ne_true ((stop i false (.inr m)).symm.trans e))
    simp [empty,a]

theorem necessary (clean : Clean p) (h : Good p s) : cost p ≤ depth s := by
  induction s generalizing p with
  | answer a => rw [must h]; exact Nat.zero_le _
  | ask q l r hl hr =>
    obtain ⟨a,b⟩ := branch.mp h
    have left := hl (clean_step clean q false) a
    have right := hr (clean_step clean q true) b
    have low := lower clean q
    rw [depth]; omega

theorem works (clean : Clean p) (le : cost p ≤ d) :
    Good p (solve d p) ∧ depth (solve d p) ≤ d := by
  induction d generalizing p with
  | zero => exact ⟨finished (by omega),Nat.le_refl _⟩
  | succ d ih =>
    rw [solve]
    split
    · rename_i h
      exact ⟨finished (eq_of_beq h),Nat.zero_le _⟩
    · rename_i h
      have pos : 0 < cost p := Nat.pos_of_ne_zero (fun e => h (by simp [e]))
      have can (a : Bool) : cost (step p (next p) a) ≤ d := by have := pick clean pos a; omega
      obtain ⟨ok,l⟩ := ih (clean_step clean _ false) (can false)
      obtain ⟨yes,r⟩ := ih (clean_step clean _ true) (can true)
      exact ⟨branch.mpr ⟨ok,yes⟩,by rw [depth]; omega⟩

theorem exact_value (clean : Clean p) :
    (∃ s, Good p s ∧ depth s ≤ d) ↔ cost p ≤ d :=
  ⟨fun ⟨_,h,l⟩ => Nat.le_trans (necessary clean h) l,fun h => ⟨_,works clean h⟩⟩

theorem adaptive (n d : Nat) (large : 3 ≤ n) :
    (∃ s, Good (start n) s ∧ depth s ≤ d) ↔ n + n/2 - 1 ≤ d := by
  rw [exact_value (simple _)]
  simp [cost,start,price,show n ≠ 0 by omega,show ¬ n ≤ 2 by omega]

end Delegation.Elimination
