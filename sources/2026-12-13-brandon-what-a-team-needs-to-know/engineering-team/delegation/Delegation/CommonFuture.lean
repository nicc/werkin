import Delegation.CommonDecision
import Delegation.Memory
import Delegation.Numbering

/-!
A one-time, possibly corrupted private reading followed by a common
sequence of events. Readers must implement one stationary policy on
the true state. They need not know the state or see each other's logs.
-/
namespace Delegation.CommonFuture
open CommonDecision Memory

variable {X E Y I O : Type} (t : Machine X E Y) (v : X → O → Prop)

def Decoder (b : Nat) :=
  ∃ init : O → Bits b, ∃ run : Machine (Bits b) E Y,
    ∀ x o, v x o → response run (init o) = response t x

def Identifies :=
  ∃ d : O → List E → Y, ∀ x o, v x o → d o = response t x

/-- The entire memory lower bound is attained even when the initializer
has to use the uncertain observation. Every state must have a report. -/
theorem factor [Nonempty X] (live : ∀ x, ∃ o, v x o) (b : Nat) :
    Decoder t v b ↔ Identifies t v ∧ Fits t b := by
  classical
  constructor
  · rintro ⟨put,run,ok⟩
    exact ⟨⟨fun o => response run (put o),ok⟩,
      ⟨fun x => put (Classical.choose (live x)),run,
        fun x => ok x _ (Classical.choose_spec (live x))⟩⟩
  · rintro ⟨⟨d,valid⟩,write,run,ok⟩
    let pick (o : O) := if h : ∃ x, v x o then Classical.choose h
      else Classical.choice (inferInstance : Nonempty X)
    refine ⟨write ∘ pick,run,?_⟩
    intro x o atX
    have h : ∃ x, v x o := ⟨x,atX⟩
    have present : v (pick o) o := by simp only [pick,dif_pos h,Classical.choose_spec h]
    exact (ok _).trans ((valid _ o present).symm.trans (valid _ o atX))

def Confused (x y : X) := ∃ o, v x o ∧ v y o

theorem information [Nonempty X] :
    Identifies t v ↔ ∀ x y, Confused v x y → Equivalent t x y := by
  classical
  constructor
  · rintro ⟨d,h⟩ x y ⟨o,a,b⟩
    exact (h _ o a).symm.trans (h _ o b)
  · intro h
    let pick (o : O) := if m : ∃ x, v x o then Classical.choose m
      else Classical.choice (inferInstance : Nonempty X)
    refine ⟨fun o => response t (pick o),?_⟩
    intro x o a
    have m : ∃ x, v x o := ⟨x,a⟩
    exact h _ _ ⟨o,by simp only [pick,dif_pos m,Classical.choose_spec m],a⟩

variable (step : X → E → X) (reads : I → X → O → Prop)

/-- A link can be inherited from any common suffix applied to one pair
of initially confusable cases. Adjacent links may use different suffixes. -/
def Inherited (z w : X) := ∃ i x y, Confused (reads i) x y ∧
    ∃ es : List E, es.foldl step x = z ∧ es.foldl step y = w

theorem symmetric (x y : X) : Inherited step reads x y → Inherited step reads y x := by
  rintro ⟨i,u,v,⟨o,a,b⟩,es,eq,other⟩
  exact ⟨i,v,u,⟨o,b,a⟩,es,other,eq⟩

theorem inherited_iff [Nonempty X] (p : X → Bool) :
    (∀ i, Identifies ⟨step,p⟩ (reads i)) ↔ Shared (Inherited step reads) p := by
  simp only [information]
  constructor
  · rintro h z w ⟨i,x,y,a,es,rfl,rfl⟩
    exact congrFun (h i x y a) es
  · intro h i x y a
    exact funext fun es => h _ _ ⟨i,x,y,a,es,rfl,rfl⟩

/-- The strongest obstruction can join observations at *different*
times. It characterizes a single state-based policy for all histories. -/
theorem possible [Nonempty X] (must ban : X → Prop) :
    (∃ p, Legal must ban p ∧ ∀ i, Identifies (E := E) ⟨step,p⟩ (reads i)) ↔
    ∀ x y, must x → ban y → ¬ Reach (Inherited step reads) x y := by
  simp only [inherited_iff]
  exact cut (symmetric step reads)

theorem common_size [Nonempty X] [Nonempty I] (live : ∀ i x, ∃ o, reads i x o)
    (p : X → Bool) (b : Nat) :
    (∀ i, Decoder ⟨step,p⟩ (reads i) b) ↔
      Shared (Inherited step reads) p ∧ Fits (E := E) ⟨step,p⟩ b := by
  simp only [← inherited_iff,factor _ _ (live _)]
  exact ⟨fun h => ⟨fun i => (h i).1,(h (Classical.choice inferInstance)).2⟩,
    fun h i => ⟨h.1 i,h.2⟩⟩

end Delegation.CommonFuture
