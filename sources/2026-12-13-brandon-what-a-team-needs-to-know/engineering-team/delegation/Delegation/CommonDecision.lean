import Delegation.Sums
import Delegation.Optimization
import Delegation.Counting
import Delegation.Tables

/-! An identical decision must be independently reproducible by
multiple observers. Each unresolved class forces agreement. -/
namespace Delegation.CommonDecision

variable {X I V : Type} {must ban : X → Prop}

def Legal (must ban : X → Prop) (p : X → Bool) :=
  (∀ x, must x → p x = true) ∧ ∀ x, ban x → p x = false

def Shared (R : X → X → Prop) (p : X → Bool) :=
  ∀ x y, R x y → p x = p y

def Independently (v : I → X → V) (p : X → Bool) :=
  ∃ decode : I → V → Bool, ∀ i x, decode i (v i x) = p x

def Merges (v : I → X → V) (x y : X) := ∃ i, v i x = v i y

theorem separate_readers (v : I → X → V) (p : X → Bool) :
    Independently v p ↔ Shared (Merges v) p := by
  classical
  constructor
  · rintro ⟨d,ok⟩ x y ⟨i,eq⟩
    rw [← ok i x,eq,ok]
  · intro h
    refine ⟨fun i z => decide (∃ x, v i x = z ∧ p x = true),?_⟩
    intro i x
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact ⟨fun ⟨y,a,b⟩ => (h x y ⟨i,a.symm⟩).trans b,fun b => ⟨x,rfl,b⟩⟩

inductive Reach (R : X → X → Prop) (start : X) : X → Prop where
  | here : Reach R start start
  | step {x y} : Reach R start x → R x y → Reach R start y

theorem along {R : X → X → Prop} {p : X → Bool} (h : Shared R p) {x y : X}
    (path : Reach R x y) : p x = p y := by
  induction path with
  | here => rfl
  | step _ e prev => exact prev.trans (h _ _ e)

theorem cut {R : X → X → Prop} (sym : ∀ x y, R x y → R y x) :
    (∃ p, Legal must ban p ∧ Shared R p) ↔
      ∀ x y, must x → ban y → ¬ Reach R x y := by
  classical
  constructor
  · rintro ⟨p,law,h⟩ x y a b path
    exact Bool.false_ne_true ((law.2 y b).symm.trans ((along h path).symm.trans (law.1 x a)))
  · intro h
    let needed (y : X) := ∃ x, must x ∧ Reach R x y
    refine ⟨fun x => decide (needed x),⟨fun x a => decide_eq_true ⟨x,a,.here⟩,?_⟩,?_⟩
    · intro y b
      exact decide_eq_false (fun ⟨x,a,path⟩ => h x y a b path)
    · intro x y e
      have both : needed x ↔ needed y :=
        ⟨fun ⟨z,a,path⟩ => ⟨z,a,.step path e⟩,fun ⟨z,a,path⟩ => ⟨z,a,.step path (sym x y e)⟩⟩
      simp only [both]

theorem agreement (v : I → X → V) :
    (∃ p, Legal must ban p ∧ Independently v p) ↔
      ∀ x y, must x → ban y → ¬ Reach (Merges v) x y := by
  simp only [separate_readers]
  exact cut (fun _ _ ⟨i,h⟩ => ⟨i,h.symm⟩)

namespace Receipt
inductive Event where | complete | pending | absent
open Event

def required (x : Event) := x = complete
def forbid (x : Event) := x = absent
def display : Event → Bool
  | absent => false
  | _ => true
def disk : Event → Bool
  | complete => true
  | _ => false
def view (i : Bool) := if i then display else disk

theorem individually :
    Legal required forbid display ∧ Legal required forbid disk ∧
    Independently (fun _ : Unit => display) display ∧ Independently (fun _ : Unit => disk) disk :=
  ⟨⟨by intro x e; change x = _ at e; subst x; rfl,by intro x e; change x = _ at e; subst x; rfl⟩,
    ⟨by intro x e; change x = _ at e; subst x; rfl,by intro x e; change x = _ at e; subst x; rfl⟩,
    ⟨fun _ => id,fun _ _ => rfl⟩,⟨fun _ => id,fun _ _ => rfl⟩⟩

theorem disagree : ¬ ∃ p, Legal required forbid p ∧ Independently view p := by
  intro h
  exact (agreement view).mp h complete absent rfl rfl
    (.step (.step .here (y := pending) ⟨true,rfl⟩) ⟨false,rfl⟩)

end Receipt
end Delegation.CommonDecision
