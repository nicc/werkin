import Std

/-!
A finite-branching, finite-horizon AND/OR planner. There is one public state
and no invisible read of the hidden world. A move must handle both replies.
A state may carry resource counters, evidence, time, and prior commitments.
Do not encode private facts in the public state unless already learned.
-/
namespace Delegation.Planner

inductive Plan (Q A : Type) where
  | stop (a : A)
  | ask (q : Q) (no yes : Plan Q A)
  deriving Repr, DecidableEq

structure Game (S Q A : Type) where
  terminal : S → List A
  moves : S → List Q
  next : S → Q → Bool → S

variable {S Q A : Type}

def height : Plan Q A → Nat
  | .stop _ => 0
  | .ask _ l r => max (height l) (height r) + 1

/-- All leaves must be legal actions. Both possible continuations matter. -/
def Valid (g : Game S Q A) (s : S) : Plan Q A → Prop
  | .stop a => a ∈ g.terminal s
  | .ask q l r => q ∈ g.moves s ∧ Valid g (g.next s q false) l ∧ Valid g (g.next s q true) r

def Fits (g : Game S Q A) (s : S) (n : Nat) (p : Plan Q A) : Prop :=
  Valid g s p ∧ height p ≤ n

def Solvable (g : Game S Q A) (s : S) (n : Nat) : Prop := ∃ p, Fits g s n p

theorem ask_fits (g : Game S Q A) (s : S) (n : Nat) (q : Q) (l r : Plan Q A) :
    Fits g s (n+1) (.ask q l r) ↔ q ∈ g.moves s ∧ Fits g (g.next s q false) n l ∧
      Fits g (g.next s q true) n r := by
  simp only [Fits, Valid, height, Nat.succ_le_succ_iff, Nat.max_le]
  exact ⟨fun ⟨⟨a,b,c⟩,d,e⟩ => ⟨a, ⟨b,d⟩, c,e⟩,
    fun ⟨a,⟨b,d⟩,c,e⟩ => ⟨⟨a,b,c⟩,d,e⟩⟩

/-- The first successful synthesis in catalog order. List.findSome? is lazy
in the remaining moves. A failed first reply short-circuits the second. -/
def search (g : Game S Q A) : Nat → S → Option (Plan Q A)
  | 0, s => (g.terminal s).head?.map .stop
  | n+1, s =>
    match g.terminal s with
    | a :: _ => some (.stop a)
    | [] => (g.moves s).findSome? fun q => do
      let l ← search g n (g.next s q false)
      let r ← search g n (g.next s q true)
      return .ask q l r

theorem findSome_witness {X Y : Type} {xs : List X} {f : X → Option Y} {y : Y}
    (h : xs.findSome? f = some y) : ∃ x, x ∈ xs ∧ f x = some y := by
  obtain ⟨l,x,r,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨x, by simp [eq], hit⟩

theorem search_sound (g : Game S Q A) {n : Nat} {s : S} {p : Plan Q A}
    (result : search g n s = some p) : Fits g s n p := by
  induction n generalizing s p with
  | zero =>
    cases e : g.terminal s with
    | nil => simp [search, e] at result
    | cons a tail =>
      simp [search, e] at result
      subst p
      simp [Fits, Valid, height, e]
  | succ n ih =>
    cases e : g.terminal s with
    | cons a tail =>
      simp [search, e] at result
      subst p
      simp [Fits, Valid, height, e]
    | nil =>
      simp only [search, e] at result
      obtain ⟨q,hq,sub⟩ := findSome_witness result
      cases l : search g n (g.next s q false) with
      | none => simp [l] at sub
      | some p₀ =>
        cases r : search g n (g.next s q true) with
        | none => simp [l,r] at sub
        | some p₁ =>
          simp [l,r] at sub
          subst p
          exact (ask_fits g s n q p₀ p₁).mpr ⟨hq, ih l, ih r⟩

/-- Completeness concerns the existence of some plan, not reproducing
a particular hand-written plan. -/
theorem search_complete (g : Game S Q A) {n : Nat} {s : S} {p : Plan Q A}
    (h : Fits g s n p) : ∃ result, search g n s = some result := by
  induction n generalizing s p with
  | zero =>
    cases p with
    | ask q l r => simp [Fits, height] at h
    | stop a =>
      cases e : g.terminal s with
      | nil => simp [Fits, Valid, e] at h
      | cons x xs => exact ⟨.stop x, by simp [search,e]⟩
  | succ n ih =>
    cases e : g.terminal s with
    | cons x xs => exact ⟨.stop x, by simp [search,e]⟩
    | nil =>
      cases p with
      | stop a => simp [Fits, Valid, e] at h
      | ask q l r =>
        obtain ⟨hq,hl,hr⟩ := (ask_fits g s n q l r).mp h
        obtain ⟨l',fl⟩ := ih hl
        obtain ⟨r',fr⟩ := ih hr
        cases res : search g (n+1) s with
        | some p => exact ⟨p,rfl⟩
        | none =>
          simp only [search,e,List.findSome?_eq_none_iff] at res
          have bad := res q hq
          simp [fl,fr] at bad

theorem found_iff (g : Game S Q A) (n : Nat) (s : S) :
    (search g n s).isSome = true ↔ Solvable g s n := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨p,h⟩ => ⟨p, search_sound g h⟩, fun ⟨_,h⟩ => search_complete g h⟩

theorem failed_iff (g : Game S Q A) (n : Nat) (s : S) :
    search g n s = none ↔ ¬ Solvable g s n := by
  rw [← found_iff]
  cases search g n s <;> simp

/-- A lower-bound certificate. Whatever first move is chosen, at least one
reply refutes the residual task. The adverse reply may depend on the move. -/
theorem adversary_iff (g : Game S Q A) (n : Nat) (s : S) :
    ¬ Solvable g s (n+1) ↔ g.terminal s = [] ∧
      ∀ q, q ∈ g.moves s → ∃ b, ¬ Solvable g (g.next s q b) n := by
  classical
  constructor
  · intro fail
    constructor
    · cases e : g.terminal s with
      | nil => rfl
      | cons a as => exact (fail ⟨.stop a, by simp [Fits, Valid, height, e]⟩).elim
    · intro q hq
      by_cases hl : Solvable g (g.next s q false) n
      · obtain ⟨l,hl⟩ := hl
        refine ⟨true, ?_⟩
        rintro ⟨r,hr⟩
        exact fail ⟨.ask q l r, (ask_fits g s n q l r).mpr ⟨hq,hl,hr⟩⟩
      · exact ⟨false,hl⟩
  · rintro ⟨empty,block⟩ ⟨p,fit⟩
    cases p with
    | stop a => simp [Fits,Valid,empty] at fit
    | ask q l r =>
      obtain ⟨hq,hl,hr⟩ := (ask_fits g s n q l r).mp fit
      obtain ⟨b,lose⟩ := block q hq
      cases b
      · exact lose ⟨l,hl⟩
      · exact lose ⟨r,hr⟩

/-- A structural simulation. Every old query and answer can be emulated
at the new state. The terminal action itself need not have the same name. -/
structure Simulation {S' Q' A' : Type} (g : Game S Q A) (g' : Game S' Q' A')
    (rel : S → S' → Prop) : Prop where
  done : ∀ s s', rel s s' → ∀ a, a ∈ g.terminal s → ∃ a', a' ∈ g'.terminal s'
  step : ∀ s s', rel s s' → ∀ q, q ∈ g.moves s → ∃ q', q' ∈ g'.moves s' ∧
    ∀ b', ∃ b, rel (g.next s q b) (g'.next s' q' b')

theorem transport {S' Q' A' : Type} {g : Game S Q A} {g' : Game S' Q' A'}
    {rel : S → S' → Prop} (sim : Simulation g g' rel) {s : S} {s' : S'} (related : rel s s')
    {n : Nat} (win : Solvable g s n) : Solvable g' s' n := by
  induction n generalizing s s' with
  | zero =>
    obtain ⟨p,hp⟩ := win
    cases p with
    | ask q l r => simp [Fits,height] at hp
    | stop a =>
      obtain ⟨a',ha'⟩ := sim.done _ _ related a hp.1
      exact ⟨.stop a',ha',Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := win
    cases p with
    | stop a =>
      obtain ⟨a',ha'⟩ := sim.done _ _ related a hp.1
      exact ⟨.stop a',ha',Nat.zero_le _⟩
    | ask q l r =>
      obtain ⟨hq,hl,hr⟩ := (ask_fits g s n q l r).mp hp
      obtain ⟨q',hq',simnext⟩ := sim.step _ _ related q hq
      have sub (b' : Bool) : Solvable g' (g'.next s' q' b') n := by
        obtain ⟨b,relb⟩ := simnext b'
        apply ih relb
        cases b
        · exact ⟨l,hl⟩
        · exact ⟨r,hr⟩
      obtain ⟨l',hl'⟩ := sub false
      obtain ⟨r',hr'⟩ := sub true
      exact ⟨.ask q' l' r', (ask_fits g' s' n q' l' r').mpr ⟨hq',hl',hr'⟩⟩

end Delegation.Planner
