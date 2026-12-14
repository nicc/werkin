import Delegation.Funding

/-!
A policy needs a row number and the observed outcome bit. Its running
state contains no potentially unbounded account balances. Necessity
compares it to arbitrary policies with possibly infinite private memory.
-/
namespace Delegation.Energy
open Dickson

structure Machine (M Q : Type) where
  action : M → Q
  next : M → Bool → M

variable {d k : Nat} {Q M : Type} (g : Work d k Q)

def Runs (a : Machine M Q) : Nat → M → Position d k → Prop
  | 0,_,_ => True
  | n+1,m,x =>
    a.action m ∈ g.menu x.mode ∧ ∀ b, Can g x (a.action m) b ∧
      Runs a n (a.next m b) (step g x (a.action m) b)

def Keeps (a : Machine M Q) (m : M) (x : Position d k) :=
  ∀ n, Runs g a n m x

def Finite (x : Position d k) :=
  ∃ n, ∃ a : Machine (Fin n) Q, ∃ m, Keeps g a m x

theorem runs_alive {a : Machine M Q} {m : M} {x : Position d k} {n : Nat}
    (ok : Runs g a n m x) : Alive g n x := by
  induction n generalizing m x with
  | zero => trivial
  | succ n ih =>
    exact ⟨a.action m,ok.1,fun b => ⟨(ok.2 b).1,ih (ok.2 b).2⟩⟩

def locate (rows : Table d k Q) (x : Position d k) :=
  rows.findIdx (fun z => decide (Below z.1 x))

variable {rows : Table d k Q} {x : Position d k}

theorem locate_iff : locate rows x < rows.length ↔ covers (rows.map Prod.fst) x := by
  rw [locate,List.findIdx_lt_length]
  constructor
  · rintro ⟨z,mem,hit⟩
    exact ⟨z.1,List.mem_map.mpr ⟨z,mem,rfl⟩,of_decide_eq_true hit⟩
  · rintro ⟨a,mem,le⟩
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨z,h,decide_eq_true le⟩

def index (rows : Table d k Q) (x : Position d k) (known : covers (rows.map Prod.fst) x) :
    Fin rows.length := ⟨locate rows x,locate_iff.mpr known⟩

theorem located (known : covers (rows.map Prod.fst) x) :
    Below (rows.get (index rows x known)).1 x := by
  have bound := locate_iff.mpr known
  unfold locate at bound
  exact of_decide_eq_true (List.findIdx_getElem (w := bound))

def machine (closed : Closed g rows) : Machine (Fin rows.length) Q where
  action i := (rows.get i).2
  next i b := index rows (step g (rows.get i).1 (rows.get i).2 b)
    (((closed _ (rows.get_mem i)).2 b).2)

theorem invariant (closed : Closed g rows) (i : Fin rows.length) (le : Below (rows.get i).1 x) :
    (rows.get i).2 ∈ g.menu x.mode ∧ ∀ b, Can g x (rows.get i).2 b ∧
      Below (rows.get ((machine g closed).next i b)).1 (step g x (rows.get i).2 b) := by
  have row := closed _ (rows.get_mem i)
  refine ⟨le.1 ▸ row.1,?_⟩
  intro b
  exact ⟨allowed_more _ le (row.2 b).1,
    below_trans (located (row.2 b).2) (step_mono _ le _ b)⟩

theorem keeps (closed : Closed g rows) (i : Fin rows.length) (le : Below (rows.get i).1 x) :
    Keeps g (machine g closed) i x := by
  intro n
  induction n generalizing i x with
  | zero => trivial
  | succ n ih =>
    have h := invariant g closed i le
    exact ⟨h.1,fun b => ⟨(h.2 b).1,ih _ (h.2 b).2⟩⟩

def plan (x : Position d k) := solve g ⟨[],x⟩

theorem positive (hit : plan g x = .ok rows) :
    covers (rows.map Prod.fst) x ∧ Closed g rows := by
  have h := audit g ⟨[],x⟩
  rw [← plan,hit] at h
  exact h

theorem negative {n : Nat} (miss : plan g x = .error n) :
    ¬Alive g n x := by
  have h := audit g ⟨[],x⟩
  rw [← plan,miss] at h
  exact h

theorem realized (hit : plan g x = .ok rows) : Finite g x := by
  obtain ⟨start,closed⟩ := positive g hit
  exact ⟨rows.length,machine g closed,index rows x start,keeps g closed _ (located start)⟩

theorem compact (x : Position d k) : Finite g x ↔ ∀ n, Alive g n x := by
  constructor
  · rintro ⟨_,_,_,ok⟩ n
    exact runs_alive _ (ok n)
  · intro all
    cases hit : plan g x with
    | error n => exact (negative _ hit (all n)).elim
    | ok rows => exact realized g hit

theorem finite_enough (x : Position d k) :
    (∃ M : Type, ∃ a : Machine M Q, ∃ m, Keeps g a m x) ↔ Finite g x := by
  constructor
  · rintro ⟨_,_,_,ok⟩
    exact (compact g x).mpr (fun n => runs_alive g (ok n))
  · rintro ⟨n,a,m,valid⟩
    exact ⟨Fin n,a,m,valid⟩

theorem verdict (x : Position d k) :
    (∃ rows, plan g x = .ok rows) ↔ ∀ n, Alive g n x := by
  constructor
  · rintro ⟨rows,hit⟩
    exact (compact g x).mp (realized _ hit)
  · intro all
    cases hit : plan g x with
    | error n => exact (negative _ hit (all n)).elim
    | ok rows => exact ⟨rows,rfl⟩

end Delegation.Energy
