import Delegation.Whole

/-!
When there are several minimum-cost repairs, their pointwise
conjunctions and disjunctions are themselves optimal. In particular
all flexible verdicts can take their conservative values together,
or all their permissive values together.
-/
namespace Delegation.CommonDecision
open Load
variable {X I : Type} {j : Job X I} {p q : X → Bool} {e : I}

def lower (p q : X → Bool) := fun x => p x && q x
def upper (p q : X → Bool) := fun x => p x || q x
def fee (j : Job X I) (p : X → Bool) (e : I) := if mixed j p e then j.fee e else 0

theorem uniform (h : mixed j p e = false) : ∃ b, ∀ x, x ∈ j.cell e → p x = b := by
  by_cases empty : j.cell e = []
  · exact ⟨false,by simp [empty]⟩
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ empty
  refine ⟨p y,fun x hx => ?_⟩
  exact Classical.byContradiction fun d =>
    Bool.false_ne_true (h.symm.trans ((mixed_iff _ _ _).mpr ⟨_,hx,_,hy,d⟩))

theorem agree (h : ∀ x, x ∈ j.cell e → p x = q x) : mixed j p e = mixed j q e := by
  rw [Bool.eq_iff_iff,mixed_iff,mixed_iff]
  constructor <;> rintro ⟨x,m,y,n,d⟩ <;> exact ⟨x,m,y,n,by simpa [h _ m,h _ n] using d⟩

theorem const (h : ∀ x, x ∈ j.cell e → p x = b) : mixed j p e = false := by
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨x,m,y,n,z⟩ := (mixed_iff _ _ _).mp a
  exact z ((h _ m).trans (h _ n).symm)

theorem no_split (h : mixed j p e = false) (q : X → Bool) :
    (mixed j (lower p q) e = false ∧ mixed j (upper p q) e = mixed j q e) ∨
    (mixed j (lower p q) e = mixed j q e ∧ mixed j (upper p q) e = false) := by
  obtain ⟨b,all⟩ := uniform h
  cases b with
  | false => exact .inl ⟨const (b := false) (fun x m => by simp [lower,all x m]),
      agree (fun x m => by simp [upper,all x m])⟩
  | true => exact .inr ⟨agree (fun x m => by simp [lower,all x m]),
      const (b := true) (fun x m => by simp [upper,all x m])⟩

theorem local_bound (j : Job X I) (p q : X → Bool) (e : I) :
    fee j (lower p q) e + fee j (upper p q) e ≤ fee j p e + fee j q e := by
  unfold fee
  cases a : mixed j p e
  · rcases no_split a q with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r]
  cases b : mixed j q e
  · have l : lower p q = lower q p := by funext x; simp [lower,Bool.and_comm]
    have r : upper p q = upper q p := by funext x; simp [upper,Bool.or_comm]
    rw [l,r]
    rcases no_split b p with ⟨i,k⟩|⟨i,k⟩ <;> simp [i,k,a]
  · split <;> split <;> simp

theorem submodular (j : Job X I) (p q : X → Bool) :
    bill j (lower p q) + bill j (upper p q) ≤ bill j p + bill j q := by
  unfold bill spend
  rw [← Sums.add,← Sums.add]
  exact Load.mono fun i _ => local_bound j p q i

theorem combine (a : Allowed j p) (b : Allowed j q) :
    Allowed j (lower p q) ∧ Allowed j (upper p q) := by
  have ok (i : I) (m : i ∈ j.edges) (off : j.editable i = false) :
      mixed j (lower p q) i = false ∧ mixed j (upper p q) i = false := by
    have left := Bool.eq_false_iff.mpr (fun v => Bool.false_ne_true (off.symm.trans (a.2 i m v)))
    have right := Bool.eq_false_iff.mpr (fun v => Bool.false_ne_true (off.symm.trans (b.2 i m v)))
    rcases no_split left q with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,right]
  constructor
  · refine ⟨⟨fun x h => by simp [lower,a.1.1 _ h,b.1.1 _ h],
      fun x h => by simp [lower,a.1.2 _ h]⟩,?_⟩
    intro i m eq
    cases h : j.editable i
    · exact (Bool.false_ne_true ((ok i m h).1.symm.trans eq)).elim
    · rfl
  · refine ⟨⟨fun x h => by simp [upper,a.1.1 _ h],
      fun x h => by simp [upper,a.1.2 _ h,b.1.2 _ h]⟩,?_⟩
    intro i m eq
    cases h : j.editable i
    · exact (Bool.false_ne_true ((ok i m h).2.symm.trans eq)).elim
    · rfl

def Best (j : Job X I) (p : X → Bool) :=
  Allowed j p ∧ ∀ r, Allowed j r → bill j p ≤ bill j r

theorem lattice (a : Best j p) (b : Best j q) :
    Best j (lower p q) ∧ Best j (upper p q) := by
  obtain ⟨l,h⟩ := combine a.1 b.1
  have c := submodular j p q
  have one := b.2 _ h
  have two := b.2 _ l
  exact ⟨⟨l,fun r ok => Nat.le_trans (by omega) (a.2 r ok)⟩,
    ⟨h,fun r ok => Nat.le_trans (by omega) (a.2 r ok)⟩⟩

end Delegation.CommonDecision
