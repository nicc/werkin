import Delegation.Segments

/-!
A sufficient condition for exact abstraction, including rounds and
message alphabet. Abstract observations can be computed locally. Each
actor separately can lift an abstract observation to compatible concrete
inputs. There need be no single lift compatible with every actor.
-/
namespace Delegation.First

variable {I M A : Type}

def Exact (s : Staff I) (f : Run → A) (p : Protocol I M) (d : Nat) :=
  Local s p d ∧ ∀ x y, Same s p d x y ↔ f x = f y

def CanTell (s : Staff I) (f : Run → A) (d : Nat) :=
  ∃ (Z : Type) (p : Protocol I Z), Exact s f p d

structure Abstraction (s : Staff I) (a : Staff I) (map : Run → Run) where
  roster : s.people = a.people
  lift : Run → Run
  onto : ∀ x, map (lift x) = x
  sees : ∀ i, i ∈ s.people → ∀ x y, Sees (s.view i) x y →
    Sees (a.view i) (map x) (map y)
  coupling : ∀ i, i ∈ a.people → ∀ x y, Sees (a.view i) x y →
    ∃ u v, map u = x ∧ map v = y ∧ Sees (s.view i) u v

def recode (p : Protocol I M) (map : Run → Run) : Protocol I M :=
  fun t i x => p t i (map x)

variable {s a : Staff I} {map : Run → Run} {p : Protocol I M} {f : Run → A} {d : Nat}

theorem record {h : Run → Run} {x y : Run} (roster : s.people = a.people) :
    Same s (recode p h) d x y ↔ Same a p d (h x) (h y) := by
  simp only [Same,recode,roster]

theorem expand (b : Abstraction s a map) (ok : Exact a f p d) :
    Exact s (f ∘ map) (recode p map) d := by
  refine ⟨?_,fun x y => (record b.roster).trans (ok.2 _ _)⟩
  intro t lt i m x y v same
  exact ok.1 _ lt i (b.roster ▸ m) _ _ (b.sees i m x y v) ((record b.roster).mp same)

theorem contract (b : Abstraction s a map) (ok : Exact s (f ∘ map) p d) :
    Exact a f (recode p b.lift) d := by
  constructor
  · intro t lt i m x y v same
    obtain ⟨u,w,left,right,agree⟩ := b.coupling i m x y v
    have l := (ok.2 (b.lift x) u).mpr (by simp [left,b.onto])
    have r := (ok.2 w (b.lift y)).mpr (by simp [right,b.onto])
    have h := (record b.roster.symm).mp same
    have a' : Same s p t u w := by
      intro j h' k km
      have jd := Nat.lt_trans h' lt
      exact (l j jd k km).symm.trans ((h j h' k km).trans (r j jd k km).symm)
    have sm : i ∈ s.people := b.roster.symm ▸ m
    exact (l t lt i sm).trans ((ok.1 t lt i sm u w agree a').trans (r t lt i sm))
  · intro x y
    rw [record b.roster.symm,ok.2]
    simp [b.onto]

/-- A translation in both directions without changing a single message
on any input, up to the abstraction map. -/
theorem remove_detail (b : Abstraction s a map) (f : Run → A) (d : Nat) :
    CanTell s (f ∘ map) d ↔ CanTell a f d := by
  constructor
  · rintro ⟨Z,p,h⟩
    exact ⟨Z,_,contract b h⟩
  · rintro ⟨Z,p,h⟩
    exact ⟨Z,_,expand b h⟩

theorem exact_first (s : Staff I) (n d : Nat) :
    CanTell s (first n) d ↔ Feasible s n d := by
  constructor
  · rintro ⟨Z,p,loc,h⟩
    exact ⟨Z,p,loc,fun x y => (h x y).mpr,fun x y => (h x y).mp⟩
  · rintro ⟨Z,p,loc,priv,sol⟩
    exact ⟨Z,p,loc,fun x y => ⟨sol x y,priv x y⟩⟩

theorem preserved (b : Abstraction s a map) (ok : Exact s (f ∘ map) p d)
    {r : Nat} (lt : r < d) {i : I} (mem : i ∈ s.people) (x : Run) :
    recode (recode p b.lift) map r i x = p r i x :=
  (ok.2 _ _).mpr (by simp [b.onto] : (f ∘ map) (b.lift (map x)) = (f ∘ map) x) r lt i mem

end Delegation.First
