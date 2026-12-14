import Delegation.Dickson

/-!
Exploration terminates as soon as it closes a branch that revisits a
mode with no smaller balances. The proof permits arbitrary next states.
It requires neither a bound on balances nor a user-selected horizon.
-/
namespace Delegation.Dickson

theorem well_founded_of_no_chain {X : Type} (r : X → X → Prop)
    (blocked : ∀ f : Nat → X, (∀ i, r (f (i+1)) (f i)) → False) : WellFounded r := by
  apply WellFounded.intro
  intro start
  apply Classical.byContradiction
  intro bad
  let Open := {x : X // ¬Acc r x}
  have step (x : Open) : ∃ y : Open, r y.val x.val := by
    apply Classical.byContradiction
    intro none
    apply x.property
    apply Acc.intro
    intro y less
    apply Classical.byContradiction
    exact fun notAcc => none ⟨⟨y,notAcc⟩,less⟩
  let move := fun x => Classical.choose (step x)
  let f : Nat → Open := Nat.rec (motive := fun _ => Open) ⟨start,bad⟩ (fun _ x => move x)
  exact blocked (fun i => (f i).val) (fun i => Classical.choose_spec (step (f i)))

structure Trail (d k : Nat) where
  earlier : List (Position d k)
  here : Position d k

variable {d k : Nat}

def seen (p : Trail d k) := p.earlier.any (fun z => decide (Below z p.here))

theorem seen_iff (p : Trail d k) :
    seen p = true ↔ ∃ z, z ∈ p.earlier ∧ Below z p.here := by
  simp [seen]

def push (p : Trail d k) (x : Position d k) : Trail d k :=
  ⟨p.here::p.earlier,x⟩

def Deeper (child parent : Trail d k) :=
  seen parent ≠ true ∧ child.earlier = parent.here::parent.earlier

theorem pushed {p : Trail d k} (new : seen p ≠ true) (x : Position d k) :
    Deeper (push p x) p := ⟨new,rfl⟩

theorem ancestor {f : Nat → Trail d k} (steps : ∀ i, Deeper (f (i+1)) (f i))
    {i j : Nat} (lt : i < j) : (f i).here ∈ (f j).earlier := by
  obtain ⟨m,rfl⟩ := Nat.le.dest (Nat.succ_le_of_lt lt)
  induction m with
  | zero =>
    rw [Nat.add_zero,(steps i).2]
    exact List.mem_cons_self
  | succ m ih =>
    rw [← Nat.add_assoc,(steps (i+1+m)).2]
    exact List.mem_cons_of_mem _ (ih (by omega))

theorem terminates (d k : Nat) : WellFounded (Deeper (d := d) (k := k)) := by
  apply well_founded_of_no_chain
  intro f all
  obtain ⟨i,j,less,le⟩ := good_pair (fun n => (f n).here)
  exact (all j).1 ((seen_iff _).mpr ⟨_,ancestor all less,le⟩)

instance trailOrder : WellFoundedRelation (Trail d k) where
  rel := Deeper
  wf := terminates d k

end Delegation.Dickson
