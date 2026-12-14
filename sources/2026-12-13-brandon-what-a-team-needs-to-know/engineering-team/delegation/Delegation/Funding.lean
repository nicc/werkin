import Delegation.Energy

/-!
No guessed cutoff. Return either a finite supporting table or an
explicit number of jobs the team cannot guarantee to finish. Losing
bounds need not be the shortest such bounds.
-/
namespace Delegation.Energy
open Dickson

variable {d k : Nat} {Q : Type} (g : Work d k Q)

abbrev Verdict (d k : Nat) (Q : Type) := Except Nat (Table d k Q)

def Try (p : Trail d k) (q : Q) (b : Bool) (child : Trail d k → Verdict d k Q) :=
  if Can g p.here q b then child (push p (step g p.here q b)) else .error 0

def attempt (p : Trail d k) (q : Q) (run : Bool → Verdict d k Q) : Verdict d k Q :=
  match run false with
  | .error n => .error (n+1)
  | .ok a =>
    if Can g p.here q true ∧ Below (step g p.here q false) (step g p.here q true)
    then .ok ((p.here,q)::a) else
    match run true with
    | .error n => .error (n+1)
    | .ok b => .ok ((p.here,q)::(a ++ b))

def select (test : Q → Verdict d k Q) : List Q → Verdict d k Q
  | [] => .error 1
  | q::qs =>
    match test q with
    | .ok table => .ok table
    | .error n =>
      match select test qs with
      | .ok table => .ok table
      | .error m => .error (max n m)

def solve (p : Trail d k) : Verdict d k Q :=
  if _h : seen p then .ok [] else
    select (fun q => attempt g p q (fun b =>
      if Can g p.here q b then solve (push p (step g p.here q b)) else .error 0))
      (g.menu p.here.mode)
termination_by p
decreasing_by exact pushed _h _

def Meets (x : Position d k) (q : Q) : Nat → Prop
  | 0 => True
  | n+1 => ∀ b, Can g x q b ∧ Alive g n (step g x q b)

theorem under {q : Q} {x : Position d k} {m n : Nat} (ok : Meets g x q n) (le : m ≤ n) :
    Meets g x q m := by
  cases m with
  | zero => trivial
  | succ m =>
    cases n with
    | zero => omega
    | succ n => exact fun b => ⟨(ok b).1,shorter g (ok b).2 (by omega)⟩

def Correct (p : Trail d k) (qs : List Q) : Verdict d k Q → Prop
  | .ok rows => Supports g p rows
  | .error n => 0 < n ∧ ∀ q, q ∈ qs → ¬Meets g p.here q n

def Audit (p : Trail d k) : Verdict d k Q → Prop
  | .ok rows => Supports g p rows
  | .error n => ¬Alive g n p.here

theorem selected {p : Trail d k} {test : Q → Verdict d k Q} {qs : List Q}
    (ok : ∀ q, q ∈ qs → Correct g p [q] (test q)) : Correct g p qs (select test qs) := by
  induction qs with
  | nil => exact ⟨by decide,by simp⟩
  | cons q qs ih =>
    have first := ok q List.mem_cons_self
    have rest := ih (fun z mem => ok z (List.mem_cons_of_mem _ mem))
    rw [select]
    cases e : test q with
    | ok rows => rw [e] at first; exact first
    | error n =>
      rw [e] at first
      cases f : select test qs with
      | ok rows => rw [f] at rest; exact rest
      | error m =>
        rw [f] at rest
        refine ⟨Nat.lt_of_lt_of_le first.1 (Nat.le_max_left _ _),?_⟩
        intro z mem works
        rcases List.mem_cons.mp mem with eq | old
        · subst z
          exact first.2 _ List.mem_cons_self (under g works (Nat.le_max_left _ _))
        · exact rest.2 _ old (under g works (Nat.le_max_right _ _))

def Progress (p : Trail d k) (q : Q) (b : Bool) : Verdict d k Q → Prop
  | .ok rows => Can g p.here q b ∧ Supports g (push p (step g p.here q b)) rows
  | .error n => ¬ (Can g p.here q b ∧ Alive g n (step g p.here q b))

theorem share {p : Trail d k} {q : Q} {rows : Table d k Q}
    (legal : q ∈ g.menu p.here.mode)
    (l : Can g p.here q false ∧ Supports g (push p (step g p.here q false)) rows)
    (better : Can g p.here q true ∧ Below (step g p.here q false) (step g p.here q true)) :
    Supports g p ((p.here,q)::rows) := by
  let all := context p.earlier ((p.here,q)::rows)
  have sub : context (p.here::p.earlier) rows ⊆ all := by
    intro x hx
    simp only [context,all,List.map_cons,List.mem_append,List.mem_cons] at hx ⊢
    rcases hx with (e|h)|h
    · exact .inr (.inl e)
    · exact .inl h
    · exact .inr (.inr h)
  refine ⟨⟨p.here,by simp [context],below_refl _⟩,?_⟩
  intro z mem
  rcases List.mem_cons.mp mem with eq|old
  · subst z
    have covered := covers_mono sub l.2.1
    refine ⟨legal,?_⟩
    rintro (_|_)
    · exact ⟨l.1,covered⟩
    · obtain ⟨y,hy,low⟩ := covered
      exact ⟨better.1,_,hy,below_trans low better.2⟩
  · exact good_mono _ sub (l.2.2 z old)

theorem attempted {p : Trail d k} {q : Q} {run : Bool → Verdict d k Q}
    (legal : q ∈ g.menu p.here.mode) (ok : ∀ b, Progress g p q b (run b)) :
    Correct g p [q] (attempt g p q run) := by
  have fails {b : Bool} {n : Nat} (h : Progress g p q b (.error n)) :
      Correct g p [q] (.error (n+1)) := by
    refine ⟨Nat.zero_lt_succ _,?_⟩
    intro z mem can
    have eq := List.mem_singleton.mp mem
    subst z
    exact h (can b)
  rw [attempt]
  have l := ok false
  have r := ok true
  cases first : run false with
  | error n => rw [first] at l; exact fails l
  | ok left =>
    rw [first] at l
    dsimp only
    split
    · rename_i better
      exact share g legal l better
    · cases second : run true with
      | error n => rw [second] at r; exact fails r
      | ok right =>
        rw [second] at r
        exact merge g legal l r

theorem audit (p : Trail d k) : Audit g p (solve g p) := by
  induction p using (terminates d k).induction with
  | h p ih =>
    rw [solve]
    split
    · rename_i yes
      exact reuse g yes
    · rename_i fresh
      have next (q : Q) (b : Bool) : Progress g p q b (Try g p q b (solve g)) := by
        rw [Try]
        split
        · rename_i ok
          have proof := ih _ (pushed fresh (step g p.here q b))
          cases hit : solve g (push p (step g p.here q b)) with
          | ok rows => rw [hit] at proof; exact ⟨ok,proof⟩
          | error n => rw [hit] at proof; exact fun both => proof both.2
        · rename_i no
          exact fun both => no both.1
      let test := fun q => attempt g p q (fun b => Try g p q b (solve g))
      have spec : Correct g p (g.menu p.here.mode) (select test (g.menu p.here.mode)) :=
        selected g (fun q mem => attempted g mem (next q))
      change Audit g p (select test (g.menu p.here.mode))
      cases e : select test (g.menu p.here.mode) with
      | ok rows => rw [e] at spec; exact spec
      | error n =>
        rw [e] at spec
        cases n with
        | zero => exact (Nat.lt_irrefl _ spec.1).elim
        | succ n =>
          intro wins
          obtain ⟨q,mem,yes⟩ := wins
          exact spec.2 _ mem yes

end Delegation.Energy
