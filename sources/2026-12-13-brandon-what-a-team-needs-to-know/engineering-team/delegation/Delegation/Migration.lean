import Delegation.Gap

/-!
Transfer from the canonical rolling code to full flexibility. Keep b
extra bits at handoff, observe every new event, and allow a wait of t
events. Success means reconstructing the entire then-current window.
The combined budget b+t has an exact threshold.
-/
namespace Delegation.Gap
open Thresholds Rolling

def after (n : Nat) (x : Bits n) (events : List Bool) :=
  events.foldl (shift n) x

theorem equal_after {n : Nat} (x y : Bits n) (events : List Bool)
    (agree : ∀ i, i + events.length < n → Bits.peek n x i = Bits.peek n y i) :
    after n x events = after n y events := by
  induction events generalizing x y with
  | nil => exact Bits.ext (fun i hi => agree i hi)
  | cons b bs ih =>
    apply ih (shift n x b) (shift n y b)
    intro i le
    rw [List.length_cons] at agree
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        change Bool × Bits n at x y
        obtain ⟨_,_⟩ := x
        obtain ⟨_,_⟩ := y
        rfl
    | succ i =>
      rw [Queue.moved _ _ _ _ (by omega),Queue.moved _ _ _ _ (by omega)]
      exact agree _ (by omega)

def Transfers (n : Nat) (K : Keys) (b t : Nat) :=
  ∃ (add : Bits n → Bits b) (read : Nat → Bits b → List Bool → Bits n),
    ∀ x events, t ≤ events.length →
      read (code n K x) (add x) events = after n x events

def send (n h b : Nat) (x : Bits n) :=
  Bits.tab b (fun i => Bits.peek n x (n-h+i))

def patch (n h b : Nat) (K : Keys) (old : Nat) (extra : Bits b) :=
  Bits.tab n fun i =>
    if i < n-h then Bits.peek n (word n K old) i else Bits.peek b extra (i-(n-h))

def recover (n h b : Nat) (K : Keys) (old : Nat) (extra : Bits b) :=
  after n (patch n h b K old extra)

variable {n h b t : Nat} {K : Keys}

theorem enough (limit : ¬ Hole n K (h+1)) (budget : h ≤ b+t) (x : Bits n)
    (events : List Bool) (waited : t ≤ events.length) :
    recover n h b K (code n K x) (send n h b x) events = after n x events := by
  apply equal_after
  intro i survives
  rw [patch,Bits.peek_tab _ _ (by omega)]
  split
  · rename_i recent
    have same : SameFor n K (word n K (code n K x)) x :=
      same_code.mp (all_labels n K (in_range _ _ _))
    exact determined limit same i (by omega)
  · rename_i late
    rw [send,Bits.peek_tab _ _ (by omega),Nat.add_sub_cancel' (by omega : n-h ≤ i)]

theorem necessary (gap : Hole n K h) (ok : Transfers n K b t) : h ≤ b+t := by
  obtain ⟨add,read,works⟩ := ok
  obtain ⟨f,same,tail⟩ := hidden gap
  have rounds := length_bound gap
  let extend := fun x : Bits (h-t) => Bits.tab h (Bits.peek (h-t) x)
  let start := fun x => f (extend x)
  let events := List.replicate t false
  have size : events.length = t := List.length_replicate
  have separates (x y : Bits (h-t)) (eq : add (start x) = add (start y)) : x = y := by
    have old : code n K (start x) = code n K (start y) := same_code.mpr (same _ _)
    have histories : after n (start x) events = after n (start y) events := by
      rw [← works _ _ (by omega),← works (start y) _ (by omega),eq,old]
    apply Bits.ext
    intro i hi
    let j := n-h+i
    have fits : j + events.length < n := by unfold j; omega
    have eq' := congrArg (fun u => Bits.peek n u (j+events.length)) histories
    change Bits.peek n (events.foldl (shift n) (f (extend x))) (j+events.length) =
      Bits.peek n (events.foldl (shift n) (f (extend y))) (j+events.length) at eq'
    rw [Queue.follows _ _ _ _ fits,Queue.follows _ _ _ _ fits] at eq'
    unfold j at eq'
    rw [tail _ _ (by omega),tail _ _ (by omega)] at eq'
    unfold extend at eq'
    rw [Bits.peek_tab _ _ (by omega),Bits.peek_tab _ _ (by omega)] at eq'
    exact eq'
  have sizeBound := Bits.injection_bound (fun x => add (start x))
    ((Bits.distinct (h-t)).imp (fun {x y} ne e => ne (separates x y e)))
  rw [Bits.size] at sizeBound
  have := Counting.two_reflect sizeBound
  omega

theorem time_storage (largest : Largest n K h) (b t : Nat) :
    Transfers n K b t ↔ h ≤ b + t :=
  ⟨necessary largest.1,
    fun budget => ⟨send n h b,recover n h b K,enough largest.2 budget⟩⟩

theorem zero_supplement (largest : Largest n K h) (t : Nat) :
    (∃ read : Nat → List Bool → Bits n, ∀ x events, t ≤ events.length →
      read (code n K x) events = after n x events) ↔ h ≤ t := by
  constructor
  · rintro ⟨read,ok⟩
    have h := (time_storage largest 0 t).mp ⟨fun _ => (),fun v _ => read v,ok⟩
    omega
  · intro le
    obtain ⟨add,read,ok⟩ := (time_storage largest 0 t).mpr (by omega)
    refine ⟨fun v => read v (),?_⟩
    intro x es enough
    have eq : add x = () := Subsingleton.elim (α := Unit) _ _
    simpa only [eq] using ok x es enough

end Delegation.Gap
