import Delegation.Pareto

/-!
Vector-valued dynamic programming. Different accounts may aggregate
branches differently. The same move and the same terminal decisions must
serve all accounts. A fresh Pareto reduction is safe at each subproblem.
-/
namespace Delegation.Trade
open Planner Pareto

variable {k : Nat} {S Q A : Type}

abbrev Rules (k : Nat) (S Q A : Type) := Fin k → Score.Rule S Q A
abbrev Record (k : Nat) (Q A : Type) := Row k (Plan Q A)

variable (g : Game S Q A) (r : Rules k S Q A)

def evaluate (s : S) (p : Plan Q A) : Cost k := fun i => Score.charge g (r i) s p

def goal (n : Nat) (s : S) : Goal k (Plan Q A) :=
  fun z => Fits g s n z.2 ∧ z.1 = evaluate g r s z.2

def done (s : S) : List (Record k Q A) :=
  (g.terminal s).map fun a => (fun i => (r i).leaf s a, .stop a)

def join (s : S) (q : Q) (x y : Record k Q A) : Record k Q A :=
  (fun i => (r i).fork s q (x.1 i) (y.1 i),.ask q x.2 y.2)

def extend (s : S) (child : S → List (Record k Q A)) :=
  done g r s ++
    (g.moves s).flatMap fun q => (child (g.next s q false)).flatMap fun x =>
      (child (g.next s q true)).map fun y => join r s q x y

def solve : Nat → S → List (Record k Q A)
  | 0,s => trim (done g r s)
  | n+1,s => trim (extend g r s (solve n))

theorem done_valid {s : S} {z : Record k Q A} (n : Nat) (mem : z ∈ done g r s) :
    goal g r n s z := by
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨⟨h,Nat.zero_le _⟩,rfl⟩

theorem joined {n : Nat} {s : S} {q : Q} {x y : Record k Q A} (move : q ∈ g.moves s)
    (left : goal g r n (g.next s q false) x) (right : goal g r n (g.next s q true) y) :
    goal g r (n+1) s (join r s q x y) := by
  refine ⟨(ask_fits _ _ _ _ _ _).mpr ⟨move,left.1,right.1⟩,?_⟩
  funext i
  change (r i).fork s q (x.1 i) (y.1 i) = _
  rw [left.2,right.2]
  rfl

theorem frontier (n : Nat) (s : S) : Frontier (goal g r n s) (solve g r n s) := by
  induction n generalizing s with
  | zero =>
    rw [solve]
    apply exact_trim (fun _ mem => done_valid g r _ mem)
    rintro ⟨v,p⟩ ⟨fit,eq⟩
    cases p with
    | ask q l u => simp [Fits,height] at fit
    | stop a =>
      dsimp only at eq
      subst v
      exact ⟨_,List.mem_map.mpr ⟨a,fit.1,rfl⟩,reflexive _⟩
  | succ n ih =>
    rw [solve]
    apply exact_trim
    · intro z mem
      rcases List.mem_append.mp mem with leaf|fork
      · exact done_valid g r _ leaf
      obtain ⟨q,move,both⟩ := List.mem_flatMap.mp fork
      obtain ⟨x,mx,someY⟩ := List.mem_flatMap.mp both
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp someY
      exact joined g r move ((ih _).sound _ mx) ((ih _).sound _ my)
    · rintro ⟨v,p⟩ ⟨fit,eq⟩
      dsimp only at eq
      subst v
      cases p with
      | stop a =>
        exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,fit.1,rfl⟩)),reflexive _⟩
      | ask q l u =>
        obtain ⟨move,left,right⟩ := (ask_fits _ _ _ _ _ _).mp fit
        obtain ⟨x,hx,low⟩ := (ih _).covers (evaluate g r (g.next s q false) l,l) ⟨left,rfl⟩
        obtain ⟨y,hy,high⟩ := (ih _).covers (evaluate g r (g.next s q true) u,u) ⟨right,rfl⟩
        refine ⟨join r s q x y,?_,fun i =>
          (r i).monotone _ _ _ _ _ _ (low i) (high i)⟩
        exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,move,
          List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩⟩))

end Delegation.Trade
