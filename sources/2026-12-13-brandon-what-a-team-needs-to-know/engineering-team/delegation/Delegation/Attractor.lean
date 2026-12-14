import Delegation.Iteration
import Delegation.Planner

/-!
The same one-step operation gives finite completion from below and
perpetual safety from above. The sets need not agree. A runbook
allowed to wait forever might protect a service while never shipping.
-/
namespace Delegation.Attractor
open Planner Iteration
variable {S Q A : Type} (g : Game S Q A)

def good (f : S → Bool) (s : S) (q : Q) :=
  f (g.next s q false) && f (g.next s q true)

def choose (f : S → Bool) (s : S) : Option (A ⊕ Q) :=
  match g.terminal s with
  | a :: _ => some (.inl a)
  | [] => ((g.moves s).find? (good g f s)).map Sum.inr

def advance (f : S → Bool) (s : S) :=
  !(g.terminal s).isEmpty || (g.moves s).any (good g f s)

theorem progress {f : S → Bool} {s : S} :
    advance g f s = true ↔ (∃ a, a ∈ g.terminal s) ∨
      ∃ q, q ∈ g.moves s ∧ f (g.next s q false) = true ∧ f (g.next s q true) = true := by
  cases h : g.terminal s <;> simp [advance,h,List.any_eq_true,good]

theorem picks {f : S → Bool} {s : S} (ready : advance g f s = true) :
    (∃ a, choose g f s = some (.inl a) ∧ a ∈ g.terminal s) ∨
    ∃ q, choose g f s = some (.inr q) ∧ q ∈ g.moves s ∧
      f (g.next s q false) = true ∧ f (g.next s q true) = true := by
  cases h : g.terminal s with
  | cons a as => exact .inl ⟨a,by simp [choose,h],List.mem_cons_self⟩
  | nil =>
    rcases (progress g).mp ready with ⟨a,ha⟩|⟨q,hq,l,r⟩
    · simp [h] at ha
    right
    cases e : (g.moves s).find? (good g f s) with
    | none =>
      have bad := List.find?_eq_none.mp e q hq
      exact (bad (by simp [good,l,r])).elim
    | some v =>
      obtain ⟨ok,xs,ys,eq,_⟩ := List.find?_eq_some_iff_append.mp e
      exact ⟨v,by simp [choose,h,e],by simp [eq],Bool.and_eq_true _ _ |>.mp ok⟩

theorem monotone {f f' : S → Bool} (le : Sub f f') : Sub (advance g f) (advance g f') := by
  intro s win
  apply (progress g).mpr
  rcases (progress g).mp win with stop|⟨q,leg,l,r⟩
  · exact Or.inl stop
  · exact Or.inr ⟨q,leg,le _ l,le _ r⟩

def stage (seed : Bool) : Nat → S → Bool
  | 0 => fun _ => seed
  | n+1 => advance g (stage seed n)

theorem growing (n : Nat) : Sub (stage g false n) (stage g false (n+1)) := by
  induction n with
  | zero => intro s h; cases h
  | succ n ih => exact monotone g ih

theorem shrinking (n : Nat) : Sub (stage g true (n+1)) (stage g true n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact monotone g ih

theorem persist (seed : Bool) (n : Nat) (h : stage g seed n = stage g seed (n+1)) :
    stage g seed (n+1) = stage g seed (n+2) := congrArg (advance g) h

theorem fixed {seed : Bool} {tests : List S}
    (cover : Separates tests (stage g seed)) :
    stage g seed tests.length = advance g (stage g seed tests.length) := by
  cases seed
  · exact stabilize cover (growing g) (persist g false)
  · exact stabilize_down cover (shrinking g) (persist g true)

theorem sufficient {seed : Bool} {n : Nat} (fix : stage g seed n = advance g (stage g seed n))
    (k : Nat) : stage g seed (n+k) = stage g seed n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,stage,ih,← fix]

theorem reach (n : Nat) (s : S) :
    stage g false (n+1) s = true ↔ Solvable g s n := by
  induction n generalizing s with
  | zero =>
    rw [stage,progress]
    constructor
    · rintro (⟨a,mem⟩|⟨q,_,never,_⟩)
      · exact ⟨.stop a,mem,Nat.le_refl _⟩
      · cases never
    · rintro ⟨p,h⟩
      cases p with
      | stop a => exact .inl ⟨a,h.1⟩
      | ask => simp [Fits,height] at h
  | succ n ih =>
    rw [stage,progress]
    constructor
    · rintro (⟨a,mem⟩|⟨q,hq,l,r⟩)
      · exact ⟨.stop a,mem,Nat.zero_le _⟩
      · obtain ⟨x,hx⟩ := (ih _).mp l
        obtain ⟨y,hy⟩ := (ih _).mp r
        exact ⟨.ask q x y,(ask_fits g s n q x y).mpr ⟨hq,hx,hy⟩⟩
    · rintro ⟨p,h⟩
      cases p with
      | stop a => exact .inl ⟨a,h.1⟩
      | ask q l r =>
        obtain ⟨hq,hl,hr⟩ := (ask_fits g s n q l r).mp h
        exact .inr ⟨q,hq,(ih _).mpr ⟨_,hl⟩,(ih _).mpr ⟨_,hr⟩⟩

/-- Every finite winning plan starts in any pre-fixed set. -/
theorem forced {f : S → Bool} (closed : Sub (advance g f) f) {s : S} {p : Plan Q A}
    (ok : Valid g s p) : f s = true := by
  induction p generalizing s with
  | stop a => exact closed s ((progress g).mpr (.inl ⟨a,ok⟩))
  | ask q l r il ir =>
    exact closed s ((progress g).mpr (.inr ⟨q,ok.1,il ok.2.1,ir ok.2.2⟩))

theorem bounded {tests : List S} (cover : Separates tests (stage g false)) (s : S) :
    (∃ p, Valid g s p) ↔ stage g false tests.length s = true := by
  have step := fixed g cover
  constructor
  · rintro ⟨p,ok⟩
    apply forced g (f := stage g false tests.length) _ ok
    rw [← step]
    exact fun _ h => h
  · intro win
    have later : stage g false (tests.length + 1) s = true := (growing g _ s) win
    obtain ⟨p,hp⟩ := (reach g tests.length s).mp later
    exact ⟨_,hp.1⟩

end Delegation.Attractor
