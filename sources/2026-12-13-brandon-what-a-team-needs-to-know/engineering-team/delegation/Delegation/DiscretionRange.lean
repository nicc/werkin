import Delegation.IndependentReadings

/-! Which choices are forced by optimality? All individually achievable
positive verdicts can be granted together. The dual holds for negative
verdicts, although arbitrary mixtures need not be optimal. -/
namespace Delegation.IndependentReadings
open CommonDecision

variable {X I : Type} {j : Job X I}

theorem jointly {xs : List (X → Bool)} (live : xs ≠ [])
    (h : ∀ p, p ∈ xs → Best j p) :
    Best j (fun x => xs.all (fun p => p x)) ∧
    Best j (fun x => xs.any (fun p => p x)) := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    have one := h p List.mem_cons_self
    by_cases e : ps = []
    · simpa [e] using And.intro one one
    obtain ⟨l,r⟩ := ih e (fun q m => h q (List.mem_cons_of_mem _ m))
    exact ⟨(lattice one l).1,(lattice one r).2⟩

variable (w : Work) {v : Nat} {p : Rule w}

def winners (v : Nat) := (feasible w).filter fun q => bill (job w) q == v

theorem among (h : solve w = some (v,p)) (q : Rule w) :
    q ∈ winners w v ↔ Best (job w) q := by
  rw [winners,List.mem_filter,mem,beq_iff_eq]
  obtain ⟨ok,eq⟩ := (optimal w).sound _ _ h
  have top := (answer w h).1
  constructor
  · rintro ⟨a,e⟩
    exact ⟨a,fun r hr => by rw [e,← eq]; exact top.2 r hr⟩
  · rintro ⟨a,b⟩
    rw [← eq]
    exact ⟨a,Nat.le_antisymm (b _ ok) (top.2 _ a)⟩

def strict (xs : List (Rule w)) := fun x => xs.all fun q => q x
def generous (xs : List (Rule w)) := fun x => xs.any fun q => q x

theorem extremes (h : solve w = some (v,p)) :
    Best (job w) (strict w (winners w v)) ∧ Best (job w) (generous w (winners w v)) := by
  have m := (among w h p).mpr (answer w h).1
  exact jointly (List.ne_nil_of_mem m) (fun q => (among w h q).mp)

theorem optional (h : solve w = some (v,p)) (x : Fin w.cases.length) :
    strict w (winners w v) x ≠ generous w (winners w v) x ↔
      ∃ a b, Best (job w) a ∧ Best (job w) b ∧ a x ≠ b x := by
  constructor
  · intro ne
    exact ⟨_,_,(extremes w h).1,(extremes w h).2,ne⟩
  · rintro ⟨a,b,left,right,ne⟩ eq
    have top : ∀ q, Best (job w) q → q x = strict w (winners w v) x := by
      intro q ok
      have m := (among w h q).mpr ok
      cases e : strict w (winners w v) x
      · have f := eq.symm.trans e
        exact Bool.eq_false_iff.mpr fun yes => Bool.false_ne_true
          (f.symm.trans (List.any_eq_true.mpr ⟨q,m,yes⟩))
      · exact List.all_eq_true.mp e q m
    exact ne ((top a left).trans (top b right).symm)

end Delegation.IndependentReadings
