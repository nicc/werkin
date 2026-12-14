import Delegation.SmallReplies

/-!
A new role that compares two previously private bits. Computing the
present and every future label centrally takes two bits. Initializing
this memory on a public channel forces all three bits into the record,
however many rounds precede the handoff.
-/
namespace Delegation.Rehearsal

variable {S V I M : Type} {d : Nat} {p : Talk S I M} {v : I → S → V} {x y z : S}

theorem splice (loc : Local v p d) (xy : EqualThrough p d x y)
    (mix : ∀ i, v i x = v i z ∨ v i y = v i z) : EqualThrough p d x z := by
  induction d with
  | zero => intro r hr; omega
  | succ d ih =>
    have old := ih (fun r l => loc r (by omega)) (fun r l => xy r (by omega))
    intro r lt i
    by_cases early : r < d
    · exact old r early i
    rw [show r = d by omega]
    rcases mix i with a|b
    · exact loc _ (by omega) i x z a old
    · exact (xy d (by omega) i).trans (loc d (by omega) i y z b
        (fun r l j => (xy r (by omega) j).symm.trans (old r l j)))

namespace Joined
inductive Role where | live | left | right
open Role
abbrev State := Role → Bool
def view (i : Role) (x : State) := x i
def step (x : State) (_ : Unit) : State
  | live => x left != x right
  | i => x i
def showLive : Talk State Role Bool
  | _,live,x => x live
  | _,_,_ => false
def code (x : State) := (x live,x left != x right)
def speak : Talk State Role Bool := fun _ i x => x i

theorem today : Local view showLive 1 := by
  intro r lr i x y eq _
  cases i
  · exact eq
  · rfl
  · rfl

theorem now_eq {x y : State} : EqualThrough showLive 1 x y ↔ x live = y live := by
  constructor
  · exact fun h => h 0 (by decide) live
  · intro h r _ i
    cases i <;> simp [showLive,h]

theorem minimal {x y : State} : Future step showLive 1 x y ↔ code x = code y := by
  constructor
  · intro h
    exact Prod.ext (now_eq.mp (h [])) (now_eq.mp (h [()]))
  · intro eq es
    apply now_eq.mpr
    induction es generalizing x y with
    | nil => exact congrArg Prod.fst eq
    | cons e es ih =>
      apply ih
      have a := congrArg Prod.snd eq
      change (x left != x right) = (y left != y right) at a
      simp [code,step,a]

theorem forces_all {q : Talk State Role M} (loc : Local view q d)
    (works : ∀ x y, EqualThrough q d x y → Future step showLive 1 x y)
    {x y : State} (eq : EqualThrough q d x y) : x = y := by
  let z : State := fun i => match i with | left => y left | _ => x i
  have xz : EqualThrough q d x z := by
    apply splice loc eq
    intro i
    cases i <;> simp [z,view]
  have a := minimal.mp (works x y eq)
  have b := minimal.mp (works x z xz)
  simp only [code,Prod.mk.injEq,z] at a b
  have ll : x left = y left := by
    have h := b.2
    cases hx : x left <;> cases hy : y left <;> cases hr : x right <;> simp_all
  have rr : x right = y right := by
    have h := a.2
    rw [← ll] at h
    cases hx : x right <;> cases hy : y right <;> cases hl : x left <;> simp_all
  funext i
  cases i
  · exact a.1
  · exact ll
  · exact rr

theorem tight : Local view speak 1 ∧ ∀ x y, EqualThrough speak 1 x y ↔ x = y :=
  ⟨fun _ _ _ _ _ h _ => h,fun _ _ => ⟨fun h => funext (h 0 (by decide)),by
    rintro rfl; exact fun _ _ _ => rfl⟩⟩

theorem impossible :
    ¬ ∃ (M : Type) (d : Nat) (q : Talk State Role M), Local view q d ∧
      ∀ x y, EqualThrough q d x y ↔ Future step showLive 1 x y := by
  rintro ⟨_,_,q,loc,works⟩
  let x : State := fun _ => false
  let y : State := fun i => match i with | live => false | _ => true
  have eq : x = y := forces_all loc (fun a b => (works a b).mp)
    ((works x y).mpr (minimal.mpr rfl))
  exact Bool.false_ne_true (congrFun eq left)

end Joined
end Delegation.Rehearsal
