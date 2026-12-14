import Delegation.EqualRepairs

/-! A small executable agreement problem. List the cases, the required
positive and negative actions, and the indistinguishability cells of
each relevant reader. The examples list only nonsingleton cells. -/
namespace Delegation.IndependentReadings
open CommonDecision

structure Group where
  name : String
  members : List String
  cost : Nat
  editable : Bool

structure Work where
  title : String
  cases : List String
  required : List String
  forbidden : List String
  groups : List Group

variable (w : Work)
abbrev X := Fin w.cases.length
abbrev Rule := X w → Bool
def all := List.finRange w.cases.length

def job : Job (X w) Group where
  need x := w.cases.get x ∈ w.required
  forbid x := w.cases.get x ∈ w.forbidden
  edges := w.groups
  cell g := (all w).filter fun x => g.members.contains (w.cases.get x)
  fee := Group.cost
  editable := Group.editable

def test (p : Rule w) :=
  ((all w).all fun x => if p x then !(w.forbidden.contains (w.cases.get x))
    else !(w.required.contains (w.cases.get x))) &&
    w.groups.all (fun i => !mixed (job w) p i || i.editable)

theorem legal (p : Rule w) : test w p = true ↔ Allowed (job w) p := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,all,Counting.all_fin,true_implies]
  constructor
  · rintro ⟨act,link⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x m
      change w.cases.get x ∈ w.required at m
      cases e : p x
      · have := act x; simp [e] at this; exact (this m).elim
      · rfl
    · intro x m
      change w.cases.get x ∈ w.forbidden at m
      cases e : p x
      · rfl
      · have := act x; simp [e] at this; exact (this m).elim
    · intro i m h
      simpa [h] using link i m
  · rintro ⟨⟨yes,no⟩,ok⟩
    constructor
    · intro x
      cases h : p x
      · have a : w.cases.get x ∉ w.required :=
          fun m => Bool.false_ne_true (h.symm.trans (yes x m))
        simpa using a
      · have a : w.cases.get x ∉ w.forbidden :=
          fun m => Bool.false_ne_true ((no x m).symm.trans h)
        simpa using a
    · intro i m
      cases h : mixed (job w) p i
      · rfl
      · exact ok i m h

def feasible :=
  (Tables.enum [false,true] false (all w)).filter (test w)

theorem mem (p : Rule w) : p ∈ feasible w ↔ Allowed (job w) p := by
  have full : p ∈ Tables.enum [false,true] false (all w) :=
    Tables.all_functions _ Counting.all_fin (fun b => by cases b <;> simp) _
  simp only [feasible,List.mem_filter,full,true_and,legal]

def solve := Score.best ((feasible w).map fun p => (bill (job w) p,p))

theorem optimal : Optimization.Exact
    (fun v p => Allowed (job w) p ∧ bill (job w) p = v) (solve w) := by
  constructor
  · intro v p h
    have a := (Score.best_spec h).1
    obtain ⟨_,m,e⟩ := List.mem_map.mp a
    have ⟨b,c⟩ := Prod.mk.inj e
    subst p
    exact ⟨(mem w _).mp m,b⟩
  · rintro _ p ⟨ok,rfl⟩
    obtain ⟨⟨v,q⟩,h,l⟩ := Score.best_le (List.mem_map.mpr
      ⟨p,(mem w _).mpr ok,rfl⟩ :
        (bill (job w) p,p) ∈ (feasible w).map (fun x => (bill (job w) x,x)))
    exact ⟨_,_,h,l⟩

theorem answer {v : Nat} {p : Rule w} (h : solve w = some (v,p)) :
    Best (job w) p ∧ ∀ k, Install (job w) k ↔ v ≤ k := by
  obtain ⟨⟨ok,e⟩,low⟩ := Optimization.least (optimal w) h
  constructor
  · exact ⟨ok,fun q o => Nat.le_trans (Nat.le_of_eq e) (low _ _ ⟨o,rfl⟩)⟩
  intro k
  rw [minimize]
  exact ⟨fun ⟨q,a,b⟩ => Nat.le_trans (low _ _ ⟨a,rfl⟩) b,
    fun l => ⟨p,ok,by omega⟩⟩

theorem none_iff : solve w = none ↔ ∀ k, ¬ Install (job w) k := by
  rw [Optimization.failure (optimal w)]
  simp only [minimize]
  exact ⟨fun no _ ⟨p,ok,_⟩ => no ⟨_,p,ok,rfl⟩,
    fun no ⟨_,p,ok,e⟩ => no _ ⟨p,ok,Nat.le_of_eq e⟩⟩

end Delegation.IndependentReadings
