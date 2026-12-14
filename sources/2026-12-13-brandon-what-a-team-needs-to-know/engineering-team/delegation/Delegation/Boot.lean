import Delegation.CommonFuture
import Delegation.RootFaults

/-!
Each reader gets a single, potentially contaminated input before a public
stream starts. A reliable list of failed dependencies is optional. The
register can be completely rewritten at initialization. -/
namespace Delegation.Boot
open CommonFuture Provenance Memory

variable {X E I O R : Type}
variable (t : Machine X E Bool) (read : X → I → O) (uses : I → R → Prop)
  (k : Nat) (named : Bool)

def notice (flag : Bool) (ds : List R) := if flag then ds else []
def observation (x : X) (z : List R × (I → O)) :=
  ∃ ds, notice named ds = z.1 ∧ Could (withRoots read uses k) (x,ds) z.2

theorem live (x : X) : ∃ z, observation read uses k named x z :=
  ⟨([],read x),[],by simp [notice],Nat.zero_le _,fun _ _ => rfl⟩

theorem exact :
    Identifies t (observation read uses k named) ↔
      if named then Named read uses (response t) k
      else Exact (withRoots read uses k) (response t) := by
  cases named
  · simp only [Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨d,h⟩
      exact ⟨fun z => d ([],z),fun ⟨x,ds⟩ r a => h x _ ⟨ds,rfl,a⟩⟩
    · rintro ⟨d,h⟩
      exact ⟨fun z => d z.2,fun x z ⟨ds,_,a⟩ => h (x,ds) z.2 a⟩
  · simp only [if_true]
    constructor
    · rintro ⟨d,h⟩
      exact ⟨fun ds z => d (ds,z),fun x ds r a => h x _ ⟨ds,rfl,a⟩⟩
    · rintro ⟨d,h⟩
      refine ⟨fun z => d z.1 z.2,?_⟩
      rintro x ⟨ds,r⟩ ⟨es,e,a⟩
      change es = ds at e
      subst ds
      exact h x es r a

def quota (k : Nat) (named : Bool) := if named then k else k+k

theorem split [Nonempty X] [Nonempty O] (b : Nat) :
    Decoder t (observation read uses k named) b ↔
      Survives read uses (response t) (quota k named) ∧ Fits t b := by
  rw [factor _ _ (live _ _ _ _),exact]
  cases named
  · simp [correction,quota]
  · simp [erasures,quota]

end Delegation.Boot
