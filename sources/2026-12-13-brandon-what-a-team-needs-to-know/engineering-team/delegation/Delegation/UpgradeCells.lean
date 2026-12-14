import Delegation.CommonDecision

/-!
Each observer has cells of indistinguishable cases. A paid upgrade to
a cell supplies the truthful decision bit within it. A locked cell is
an alternative assumption about what can physically be instrumented.
-/
namespace Delegation.CommonDecision
open Load

structure Job (X I : Type) where
  need : X → Prop
  forbid : X → Prop
  edges : List I
  cell : I → List X
  fee : I → Nat
  editable : I → Bool

variable {X I : Type} (j : Job X I) (p : X → Bool) (a : I → Bool)

def mixed (e : I) :=
  (j.cell e).any fun x => (j.cell e).any fun y => p x != p y

theorem mixed_iff (e : I) :
    mixed j p e = true ↔ ∃ x, x ∈ j.cell e ∧ ∃ y, y ∈ j.cell e ∧ p x ≠ p y := by
  simp [mixed,List.any_eq_true]

def unresolved (x y : X) :=
  ∃ e, e ∈ j.edges ∧ a e = false ∧ x ∈ j.cell e ∧ y ∈ j.cell e

def CanBuy := ∀ e, e ∈ j.edges → a e = true → j.editable e = true

def spend := total j.edges (fun e => if a e then j.fee e else 0)

def Install (k : Nat) :=
  ∃ a, CanBuy j a ∧ spend j a ≤ k ∧ ∃ p, Legal j.need j.forbid p ∧ Shared (unresolved j a) p

def Allowed := Legal j.need j.forbid p ∧ CanBuy j (mixed j p)
def bill := spend j (mixed j p)

theorem enough : Shared (unresolved j (mixed j p)) p := by
  rintro x y ⟨e,_,off,l,r⟩
  exact Classical.byContradiction fun diff => Bool.false_ne_true
    (off.symm.trans ((mixed_iff j p e).mpr ⟨x,l,y,r,diff⟩))

theorem forced (valid : Shared (unresolved j a) p) (e : I) (m : e ∈ j.edges)
    (diff : mixed j p e = true) : a e = true := by
  obtain ⟨x,l,y,r,ne⟩ := (mixed_iff j p e).mp diff
  cases h : a e
  · exact (ne (valid _ _ ⟨e,m,h,l,r⟩)).elim
  · rfl

theorem minimize (k : Nat) : Install j k ↔ ∃ p, Allowed j p ∧ bill j p ≤ k := by
  constructor
  · rintro ⟨a,can,lim,p,h,v⟩
    refine ⟨p,⟨h,fun e m b => can e m (forced j p a v e m b)⟩,Nat.le_trans ?_ lim⟩
    apply Load.mono
    intro e m
    cases f : mixed j p e
    · exact Nat.zero_le _
    · simp [forced j p a v _ m f]
  · rintro ⟨p,⟨legal,h⟩,le⟩
    exact ⟨_,h,le,p,legal,enough j p⟩

theorem disconnect (k : Nat) :
    Install j k ↔ ∃ a, CanBuy j a ∧ spend j a ≤ k ∧
      ∀ x y, j.need x → j.forbid y → ¬Reach (unresolved j a) x y := by
  have sym (a : I → Bool) : ∀ x y, unresolved j a x y → unresolved j a y x :=
    fun _ _ ⟨e,m,h,l,r⟩ => ⟨e,m,h,r,l⟩
  simp only [Install,cut (sym _)]

end Delegation.CommonDecision
