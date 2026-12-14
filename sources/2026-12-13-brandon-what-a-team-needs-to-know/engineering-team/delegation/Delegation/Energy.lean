import Delegation.Trail

/-!
An infinite stream of jobs. Each mode offers finitely many workflows.
After the team picks one, an adversary chooses one of two possible
outcomes. The resulting allowance and charge apply to each account.
Outcomes are observed and surplus can be carried forward indefinitely.
-/
namespace Delegation.Energy
open Dickson Pareto

structure Outcome (d k : Nat) where
  target : Fin d
  earn : Cost k
  spend : Cost k

structure Work (d k : Nat) (Q : Type) where
  menu : Fin d → List Q
  result : Fin d → Q → Bool → Outcome d k

variable {d k : Nat} {Q : Type}

def covers (ys : List (Position d k)) (x : Position d k) :=
  ∃ y, y ∈ ys ∧ Below y x

theorem covers_mono {xs ys : List (Position d k)} {x : Position d k}
    (sub : xs ⊆ ys) (ok : covers xs x) : covers ys x := by
  obtain ⟨z,mem,low⟩ := ok
  exact ⟨z,sub mem,low⟩

theorem below_refl (x : Position d k) : Below x x := ⟨rfl,reflexive _⟩

theorem below_trans {x y z : Position d k} (a : Below x y) (b : Below y z) :
    Below x z := ⟨a.1.trans b.1,transitive a.2 b.2⟩

variable (g : Work d k Q)

def available (x : Position d k) (q : Q) (b : Bool) : Cost k :=
  fun i => x.balance i + (g.result x.mode q b).earn i

def Can (x : Position d k) (q : Q) (b : Bool) :=
  Le (g.result x.mode q b).spend (available g x q b)

instance decCan (x : Position d k) (q : Q) (b : Bool) : Decidable (Can g x q b) :=
  inferInstanceAs (Decidable (Le (g.result x.mode q b).spend (available g x q b)))

def step (x : Position d k) (q : Q) (b : Bool) : Position d k :=
  let a := g.result x.mode q b
  ⟨a.target,fun i => available g x q b i - a.spend i⟩

theorem allowed_more {x y : Position d k} {q : Q} {b : Bool}
    (le : Below x y) (ok : Can g x q b) : Can g y q b := by
  intro i
  have h := ok i
  unfold available at *
  rw [le.1] at h
  exact Nat.le_trans h (Nat.add_le_add_right (le.2 i) _)

theorem step_mono {x y : Position d k} (le : Below x y) (q : Q) (b : Bool) :
    Below (step g x q b) (step g y q b) := by
  unfold step available
  rw [le.1]
  exact ⟨rfl,fun i => Nat.sub_le_sub_right (Nat.add_le_add_right (le.2 i) _) _⟩

def Alive : Nat → Position d k → Prop
  | 0,_ => True
  | n+1,x => ∃ q, q ∈ g.menu x.mode ∧ ∀ b, Can g x q b ∧ Alive n (step g x q b)

theorem shorter {n m : Nat} {x : Position d k} (ok : Alive g n x) (le : m ≤ n) :
    Alive g m x := by
  induction m generalizing n x with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨q,mem,both⟩ := ok
      exact ⟨q,mem,fun b => ⟨(both b).1,ih (both b).2 (by omega)⟩⟩

theorem richer {n : Nat} {x y : Position d k} (le : Below x y) (ok : Alive g n x) :
    Alive g n y := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    obtain ⟨q,mem,both⟩ := ok
    rw [le.1] at mem
    exact ⟨q,mem,fun b => ⟨allowed_more _ le (both b).1,ih (step_mono _ le q b) (both b).2⟩⟩

abbrev Entry (d k : Nat) (Q : Type) := Position d k × Q
abbrev Table (d k : Nat) (Q : Type) := List (Entry d k Q)

def context (earlier : List (Position d k)) (rows : Table d k Q) :=
  earlier ++ rows.map Prod.fst

def Good (xs : List (Position d k)) (z : Entry d k Q) :=
  z.2 ∈ g.menu z.1.mode ∧ ∀ b, Can g z.1 z.2 b ∧ covers xs (step g z.1 z.2 b)

theorem good_mono {xs ys : List (Position d k)} {z : Entry d k Q} (sub : xs ⊆ ys)
    (ok : Good g xs z) : Good g ys z :=
  ⟨ok.1,fun b => ⟨(ok.2 b).1,covers_mono sub (ok.2 b).2⟩⟩

def Supports (p : Trail d k) (rows : Table d k Q) :=
  covers (context p.earlier rows) p.here ∧
  ∀ z, z ∈ rows → Good g (context p.earlier rows) z

def Closed (rows : Table d k Q) :=
  ∀ z, z ∈ rows → Good g (rows.map Prod.fst) z

theorem reuse {p : Trail d k} (hit : seen p = true) : Supports g p [] := by
  constructor
  · simpa [context,covers] using (seen_iff p).mp hit
  · simp

theorem merge {p : Trail d k} {q : Q} {left right : Table d k Q}
    (legal : q ∈ g.menu p.here.mode)
    (l : Can g p.here q false ∧ Supports g (push p (step g p.here q false)) left)
    (r : Can g p.here q true ∧ Supports g (push p (step g p.here q true)) right) :
    Supports g p ((p.here,q)::(left ++ right)) := by
  let all := (p.here,q)::(left ++ right)
  have self : p.here ∈ context p.earlier all := by simp [context,all]
  have lsub : context (p.here::p.earlier) left ⊆ context p.earlier all := by
    intro x hx
    simp only [context,all,List.map_cons,List.map_append,List.mem_append,List.mem_cons] at *
    rcases hx with (e|h)|h
    · exact .inr (.inl e)
    · exact .inl h
    · exact .inr (.inr (.inl h))
  have rsub : context (p.here::p.earlier) right ⊆ context p.earlier all := by
    intro x hx
    simp only [context,all,List.map_cons,List.map_append,List.mem_append,List.mem_cons] at *
    rcases hx with (e|h)|h
    · exact .inr (.inl e)
    · exact .inl h
    · exact .inr (.inr (.inr h))
  refine ⟨⟨_,self,below_refl _⟩,?_⟩
  intro z mem
  rcases List.mem_cons.mp mem with eq|rest
  · subst z
    refine ⟨legal,?_⟩
    rintro (_|_)
    · exact ⟨l.1,covers_mono lsub l.2.1⟩
    · exact ⟨r.1,covers_mono rsub r.2.1⟩
  · rcases List.mem_append.mp rest with h|h
    · exact good_mono _ lsub (l.2.2 z h)
    · exact good_mono _ rsub (r.2.2 z h)

end Delegation.Energy
