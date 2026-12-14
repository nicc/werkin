import Std

/-!
A continuously maintained reading. Its user sees a succession of edits,
the stored summary and the current answer. No refresh from the hidden
source takes place unless it is an explicit event in the model.
-/
namespace Delegation.Memory

structure Machine (S E Y : Type) where
  advance : S → E → S
  report : S → Y

variable {S E Y M L : Type} (t : Machine S E Y)

def response (x : S) (future : List E) := t.report (future.foldl t.advance x)

def Equivalent (x y : S) := response t x = response t y

theorem today {x y : S} (eq : Equivalent t x y) : t.report x = t.report y :=
  congrFun eq []

theorem tomorrow {x y : S} (eq : Equivalent t x y) (e : E) :
    Equivalent t (t.advance x e) (t.advance y e) :=
  funext fun es => congrFun eq (e::es)

def residual : Machine (List E → Y) E Y where
  advance f e := fun suffix => f (e::suffix)
  report f := f []

/-- The data structure can be initialized once, then maintained using
only its current state and each arriving event. -/
def Accurate (write : S → M) (run : Machine M E Y) :=
  ∀ x, response run (write x) = response t x

def Realizable (write : S → M) := ∃ run, Accurate t write run

/-- A stricter requirement. The incrementally maintained code must
equal the code obtained by re-encoding the new hidden state. -/
def Canonical (write : S → M) (run : Machine M E Y) :=
  (∀ s, run.report (write s) = t.report s) ∧
  ∀ s e, run.advance (write s) e = write (t.advance s e)

theorem canonical_accurate {write : S → M} {run : Machine M E Y}
    (ok : Canonical t write run) : Accurate t write run := by
  intro x
  funext es
  induction es generalizing x with
  | nil => exact ok.1 x
  | cons e es ih =>
    change response run (run.advance (write x) e) es = response t (t.advance x e) es
    rw [ok.2,ih]

theorem residual_suffices : Canonical t (response t) (residual (E := E) (Y := Y)) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem minimal {write : S → M} {run : Machine M E Y} (ok : Accurate t write run)
    {x y : S} (same : write x = write y) : Equivalent t x y :=
  (ok x).symm.trans ((congrArg (response run) same).trans (ok y))

theorem retract [Nonempty S] (write : S → M) :
    ∃ choose : M → S, ∀ x, write (choose (write x)) = write x := by
  classical
  let pick := fun m => if h : ∃ x, write x = m then Classical.choose h else
    Classical.choice (inferInstance : Nonempty S)
  refine ⟨pick,?_⟩
  intro x
  have ex : ∃ z, write z = write x := ⟨x,rfl⟩
  simp only [pick,dif_pos ex,Classical.choose_spec ex]

def via (write : S → M) (recover : M → S) : Machine M E Y where
  report m := t.report (recover m)
  advance m e := write (t.advance (recover m) e)

theorem roundtrip (write : S → M) (recover : M → S)
    (enough : ∀ s, Equivalent t (recover (write s)) s) :
    Accurate t write (via t write recover) := by
  intro x
  funext es
  induction es generalizing x with
  | nil => exact today t (enough x)
  | cons e es ih =>
    change response (via t write recover) (write (t.advance (recover (write x)) e)) es =
      response t x (e::es)
    rw [ih]
    exact congrFun (enough x) (e::es)

/-- Equality of the code may preserve strictly more than future
behavior. Advancing it need not reproduce a fresh encoding exactly. -/
theorem possible_iff [Nonempty S] (write : S → M) :
    Realizable t write ↔ ∀ x y, write x = write y → Equivalent t x y := by
  constructor
  · exact fun ⟨_,ok⟩ _ _ same => minimal t ok same
  · intro sep
    obtain ⟨choose,eq⟩ := retract write
    exact ⟨_,roundtrip t write choose (fun x => sep _ _ (eq x))⟩

theorem canonical_iff [Nonempty S] (write : S → M) :
    (∃ run, Canonical t write run) ↔
    ∀ x y, write x = write y → t.report x = t.report y ∧
      ∀ e, write (t.advance x e) = write (t.advance y e) := by
  constructor
  · rintro ⟨run,h,step⟩ x y same
    exact ⟨by rw [← h,← h y,same],fun e => by rw [← step,← step y,same]⟩
  · intro sep
    obtain ⟨choose,eq⟩ := retract write
    exact ⟨via t write choose,fun x => (sep _ _ (eq x)).1,fun x => (sep _ _ (eq x)).2⟩

/-- Every sufficient maintained representation can be decoded to the
same coarsest residual answer function. -/
theorem factors {write : S → M} (works : Realizable t write) :
    ∃ decode : M → List E → Y, ∀ x, decode (write x) = response t x := by
  obtain ⟨run,ok⟩ := works
  exact ⟨response run,ok⟩

end Delegation.Memory
