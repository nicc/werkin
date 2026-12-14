import Delegation.Acquire
import Delegation.Tables
import Delegation.Load

/-!
Compile a decentralized team to a finite decision problem. A branch is a
public instruction specifying one participant and a local Boolean function.
A leaf is one local action rule per participant. The program can be installed
on every worker in advance. It needs no central observer of the private inputs.
-/
namespace Delegation.Distributed
open Planner Acquire

structure Work (W I L A : Type) where
  view : I → W → L
  joint : W → (I → A) → Bool
  extra : I → Nat

abbrev Send (I L : Type) := I × (L → Bool)
abbrev Directive (I L A : Type) := I → L → A
abbrev Protocol (I L A : Type) := Plan (Send I L) (Directive I L A)

structure Catalog (I L A : Type) where
  workers : List I
  signals : List L
  acts : List A
  defaultAct : A

variable {W I L A : Type} (w : Work W I L A) (c : Catalog I L A)

structure Complete : Prop where
  workers : ∀ i, i ∈ c.workers
  signals : ∀ l, l ∈ c.signals
  acts : ∀ a, a ∈ c.acts

def bit (q : Send I L) (x : W) : Bool := q.2 (w.view q.1 x)

def transcript (x : W) : Protocol I L A → List Bool
  | .stop _ => []
  | .ask q l r =>
    let b := bit w q x
    b :: if b then transcript x r else transcript x l

/-- Evaluate at one participant. This definition takes no global world. -/
def play (i : I) (obs : L) : Protocol I L A → List Bool → Option A
  | .stop rule, [] => some (rule i obs)
  | .ask _ l _, false::bs => play i obs l bs
  | .ask _ _ r, true::bs => play i obs r bs
  | _, _ => none

def output (x : W) : Protocol I L A → I → A
  | .stop rule => fun i => rule i (w.view i x)
  | .ask q l r => if bit w q x then output x r else output x l

def charge (x : W) : Protocol I L A → Nat
  | .stop _ => 0
  | .ask q l r =>
    (w.extra q.1 + 1) + if bit w q x then charge x r else charge x l

def Delivers (ws : List W) (b : Nat) (p : Protocol I L A) : Prop :=
  ∀ x, x ∈ ws → w.joint x (output w x p) = true ∧ charge w x p ≤ b

theorem local_execution (p : Protocol I L A) (x : W) (i : I) :
    play i (w.view i x) p (transcript w x p) = some (output w x p i) := by
  induction p with
  | stop f => rfl
  | ask q l r il ir =>
    cases h : bit w q x <;> simp [play,output,transcript,h,il,ir]

theorem identical_inputs {p : Protocol I L A} {x y : W} {i : I}
    (talk : transcript w x p = transcript w y p) (sameObs : w.view i x = w.view i y) :
    output w x p i = output w y p i := by
  apply Option.some.inj
  rw [← local_execution, ← local_execution, talk, sameObs]

section Compile
variable [DecidableEq I] [DecidableEq L]

def compile : Task W (Send I L) (Directive I L A) where
  actions := Tables.enum (Tables.enum c.acts c.defaultAct c.signals)
      (fun _ => c.defaultAct) c.workers
  probes := c.workers.flatMap fun i => (Tables.enum [false,true] false c.signals).map (i, ·)
  ok x rule := w.joint x (fun i => rule i (w.view i x))
  read := bit w
  extra q := w.extra q.1

theorem full (all : Complete c) : Full (compile w c) := by
  constructor
  · intro f
    exact Tables.all_functions _ all.workers
      (Tables.all_functions _ all.signals all.acts) f
  · rintro ⟨i,p⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,all.workers i,List.mem_map.mpr ⟨p,?_,rfl⟩⟩
    exact Tables.all_functions _ all.signals (fun b => by cases b <;> simp) p

theorem cost_eq (x : W) (p : Protocol I L A) :
    price (compile w c) x p = charge w x p := by
  induction p with
  | stop a => rfl
  | ask q l r hl hr =>
    simp only [price,charge,hl,hr]
    rfl

theorem eval_eq (x : W) (p : Protocol I L A) :
    (fun i => action (compile w c) x p i (w.view i x)) = output w x p := by
  induction p with
  | stop a => rfl
  | ask q l r hl hr =>
    simp only [action,output]
    change (fun i => (if bit w q x then action (compile w c) x r
      else action (compile w c) x l) i (w.view i x)) = _
    cases e : bit w q x <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact hl
    · exact hr

theorem reduction (ws : List W) (b : Nat) (p : Protocol I L A) :
    Works (compile w c) ws b p ↔ Delivers w ws b p := by
  unfold Works Delivers
  change (∀ x, x ∈ ws → w.joint x (fun i => action (compile w c) x p i (w.view i x)) = true
      ∧ price (compile w c) x p ≤ b) ↔ _
  simp only [eval_eq,cost_eq]

def design (ws : List W) (cap : Nat) := synth (compile w c) ws cap

/-- Constructive answer for bounded public-bit protocols. The optimum
ranges over every deterministic local sender and terminal prescription,
including ones never written by the engineer. -/
theorem design_best (all : Complete c) {ws : List W} {cap b : Nat} {p : Protocol I L A}
    (found : design w c ws cap = some (b,p)) :
    b ≤ cap ∧ Delivers w ws b p ∧ ∀ k, k < b → ∀ alt, ¬ Delivers w ws k alt := by
  obtain ⟨le,ok,minimal⟩ := optimal (compile w c) (full w c all) found
  exact ⟨le,(reduction w c _ _ _).mp ok,fun k lt alt h =>
    minimal k lt alt ((reduction w c _ _ _).mpr h)⟩

theorem design_failure (all : Complete c) (ws : List W) (cap : Nat) :
    design w c ws cap = none ↔ ¬ ∃ p, Delivers w ws cap p := by
  simp only [design,impossible (compile w c) (full w c all),reduction]

/-- Minimize calls to a particular role or any nonnegative per-world,
per-sender burden subject to the hard worst-case charge. -/
def allocate (weights : W → I → Nat) (ws : List W) (cap : Nat) :=
  Load.synthesize (compile w c) (fun x q => weights x q.1) ws cap

def burden (weights : W → I → Nat) (ws : List W) (p : Protocol I L A) :=
  Load.cost (compile w c) (fun x q => weights x q.1) ws p

theorem allocate_best (all : Complete c) (weights : W → I → Nat)
    {ws : List W} {b v : Nat} {p : Protocol I L A}
    (found : allocate w c weights ws b = some (v,p)) :
    Delivers w ws b p ∧ burden w c weights ws p = v ∧
    ∀ alt, Delivers w ws b alt → v ≤ burden w c weights ws alt := by
  obtain ⟨ok,eq,low⟩ := Load.optimal (compile w c) (fun x q => weights x q.1) (full w c all) found
  exact ⟨(reduction w c _ _ _).mp ok,eq,fun alt ha =>
    low alt ((reduction w c _ _ _).mpr ha)⟩

end Compile
end Delegation.Distributed
