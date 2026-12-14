import Delegation.Thin

/-!
Public memory across jobs. Within a job the team's chosen protocol may
use private observations and an arbitrarily rich transcript. Only one
bit survives into the next assignment. Conditional on the protocol and
that bit, any listed hidden execution may occur afresh.
-/
namespace Delegation.Session
open Energy Dickson Pareto

structure Brief (d k : Nat) (Q W : Type) where
  valid : Fin d → Q → Prop
  cases : Fin d → Q → Bool → List W
  target : Fin d → Q → Bool → Fin d
  earn : Fin d → Q → Bool → Cost k
  spend : Fin d → Q → W → Cost k

variable {d k : Nat} {Q W M : Type}

def peak (f : W → Nat) : List W → Nat
  | [] => 0
  | x::xs => max (f x) (peak f xs)

theorem peak_iff (f : W → Nat) (xs : List W) (n : Nat) :
    peak f xs ≤ n ↔ ∀ x, x ∈ xs → f x ≤ n := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak,Nat.max_le,ih]

theorem reaches (f : W → Nat) {xs : List W} (has : xs ≠ []) :
    ∃ x, x ∈ xs ∧ f x = peak f xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [peak]
    by_cases here : peak f xs ≤ f x
    · exact ⟨x,List.mem_cons_self,(Nat.max_eq_left here).symm⟩
    · have more : xs ≠ [] := by
        rintro rfl
        exact here (Nat.zero_le _)
      obtain ⟨y,m,e⟩ := ih more
      exact ⟨y,List.mem_cons_of_mem _ m,by rw [e,Nat.max_eq_right (Nat.le_of_not_ge here)]⟩

variable (t : Brief d k Q W)

def viable := ∀ u q, t.valid u q → ∀ b, t.cases u q b ≠ []

def worst (u : Fin d) (q : Q) (b : Bool) : Cost k :=
  fun i => peak (fun x => t.spend u q x i) (t.cases u q b)

def grade (u : Fin d) (q : Q) (b : Bool) : Outcome d k :=
  ⟨t.target u q b,t.earn u q b,worst t u q b⟩

def game (menu : Fin d → List Q) : Work d k Q := ⟨menu,grade t⟩

def Better (u : Fin d) (p q : Q) :=
  ∀ b, t.target u p b = t.target u q b ∧
    ∀ i, worst t u p b i + t.earn u q b i ≤ worst t u q b i + t.earn u p b i

structure Complete (menu : Fin d → List Q) : Prop where
  sound : ∀ u q, q ∈ menu u → t.valid u q
  covers : ∀ u q, t.valid u q → ∃ p, p ∈ menu u ∧ Better t u p q

def Sufficient (x : Position d k) (q : Q) (b : Bool) (w : W) :=
  ∀ i, t.spend x.mode q w i ≤ x.balance i + t.earn x.mode q b i

def actual (x : Position d k) (q : Q) (b : Bool) (w : W) : Position d k :=
  ⟨t.target x.mode q b,fun i => x.balance i + t.earn x.mode q b i - t.spend x.mode q w i⟩

/-- The policy's memory updates from the bit alone. Its next choice
does not receive the world, the trace or the actual account balances. -/
def Handles (a : Machine M Q) : Nat → M → Position d k → Prop
  | 0,_,_ => True
  | n+1,m,x => t.valid x.mode (a.action m) ∧
      ∀ b w, w ∈ t.cases x.mode (a.action m) b →
        Sufficient t x (a.action m) b w ∧
        Handles a n (a.next m b) (actual t x (a.action m) b w)

def Lasts (a : Machine M Q) (m : M) (x : Position d k) := ∀ n, Handles t a n m x

variable {menu : Fin d → List Q}

theorem execution {x : Position d k} {q : Q} {b : Bool} {w : W}
    (member : w ∈ t.cases x.mode q b) (ok : Can (game t menu) x q b) :
    Sufficient t x q b w ∧ Below (step (game t menu) x q b) (actual t x q b w) := by
  have bound (i : Fin k) : t.spend x.mode q w i ≤ worst t x.mode q b i :=
    (peak_iff (fun v => t.spend x.mode q v i) _ _).mp (Nat.le_refl _) _ member
  exact ⟨fun i => Nat.le_trans (bound i) (ok i),rfl,fun i => Nat.sub_le_sub_left (bound i) _⟩

theorem follows (complete : Complete t menu) {a : Machine M Q} {n : Nat}
    {m : M} {x y : Position d k} (le : Below x y) (safe : Runs (game t menu) a n m x) :
    Handles t a n m y := by
  induction n generalizing m x y with
  | zero => trivial
  | succ n ih =>
    obtain ⟨h,both⟩ := safe
    have valid := complete.sound _ _ h
    rw [le.1] at valid
    refine ⟨valid,?_⟩
    intro b w mem
    have affordable := allowed_more _ le (both b).1
    obtain ⟨ok,more⟩ := execution t mem affordable
    exact ⟨ok,ih (below_trans (step_mono _ le _ b) more) (both b).2⟩

end Delegation.Session
