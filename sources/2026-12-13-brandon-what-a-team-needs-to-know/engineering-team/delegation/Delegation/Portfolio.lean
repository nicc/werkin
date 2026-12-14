import Delegation.Load
import Delegation.Optimization

/-!
One installed design, many independent jobs. The design may determine
the available readings, deadlines, acquisition costs and action rules.
Every job needs its own deployable adaptive plan. Fixed price is paid
once for the whole portfolio. A plan is never handed the hidden world.
-/
namespace Delegation.Portfolio
open Acquire Planner Optimization

variable {D J W Q A : Type}

structure Job (W Q A : Type) where
  task : Task W Q A
  cases : List W
  deadline : Nat
  charge : W → Q → Nat

def Legal (j : Job W Q A) : Problem (Plan Q A) := fun u p =>
  Works j.task j.cases j.deadline p ∧ Load.cost j.task j.charge j.cases p = u

def solve (j : Job W Q A) : Solution (Plan Q A) :=
  Load.synthesize j.task j.charge j.cases j.deadline

theorem job_exact {j : Job W Q A} (all : Full j.task) : Exact (Legal j) (solve j) := by
  constructor
  · intro u p hit
    have ⟨ok,charge,_⟩ := Load.optimal j.task j.charge all hit
    exact ⟨ok,charge⟩
  · rintro u p ⟨ok,rfl⟩
    cases hit : solve j with
    | none =>
      have no := (Load.failure_iff j.task j.charge all j.cases j.deadline).mp hit
      exact (no ⟨_,ok⟩).elim
    | some answer =>
      obtain ⟨v,q⟩ := answer
      have low := (Load.optimal j.task j.charge all hit).2.2 p ok
      exact ⟨v,q,rfl,low⟩

structure Study (D J W Q A : Type) where
  designs : List D
  upfront : D → Nat
  workload : List J
  job : D → J → Job W Q A

variable (s : Study D J W Q A)

def feasible : Problem (D × List (Plan Q A)) :=
  Choice s.designs s.upfront (fun d => Joint (fun j => Legal (s.job d j)) s.workload)

def design : Solution (D × List (Plan Q A)) :=
  select s.designs s.upfront (fun d => sequence (fun j => solve (s.job d j)) s.workload)

def Complete := ∀ d j, Full (s.job d j).task

/-- Optimal over every supplied design and every finite adaptive
workflow for each declared job, including non-normalized alternatives. -/
theorem design_exact (all : Complete s) : Exact (feasible s) (design s) :=
  select_exact _ _ (fun d => sequence_exact _ (fun j => job_exact (all d j)))

theorem impossible (all : Complete s) :
    design s = none ↔ ¬ ∃ u pair, feasible s u pair := failure (design_exact s all)

theorem chosen (all : Complete s) {d : D} {ps : List (Plan Q A)} {v : Nat}
    (hit : design s = some (v,d,ps)) :
    d ∈ s.designs ∧ ps.length = s.workload.length ∧
    (∀ j p, (j,p) ∈ s.workload.zip ps →
      Works (s.job d j).task (s.job d j).cases (s.job d j).deadline p) ∧
    (∀ u other, feasible s u other → v ≤ u) := by
  obtain ⟨⟨mem,_,valid,_⟩,best⟩ := least (design_exact s all) hit
  refine ⟨mem,joint_length valid,?_,best⟩
  intro j p pair
  obtain ⟨_,_,ok⟩ := component valid pair
  exact ok.1

/-- An unavailable reading costs more than the entire deadline.
This keeps the type and enumeration fixed between designs. -/
def restrict (j : Job W Q A) (active : Q → Bool) : Job W Q A :=
  { j with task := { j.task with extra := fun q => if active q then j.task.extra q else j.deadline } }

theorem restrict_full (j : Job W Q A) (active : Q → Bool) (all : Full j.task) :
    Full (restrict j active).task := ⟨all.acts,all.queries⟩

theorem restriction (j : Job W Q A) (active : Q → Bool) (p : Plan Q A) (w : W) (b : Nat)
    (bound : b ≤ j.deadline) :
    price (restrict j active).task w p ≤ b ↔
      price j.task w p ≤ b ∧ ∀ q, q ∈ trace j.task w p → active q = true := by
  induction p generalizing b with
  | stop a => simp [price,trace]
  | ask q l r il ir =>
    have expand : fee (restrict j active).task q =
        if active q then fee j.task q else j.deadline+1 := by
      simp [fee,restrict]; split <;> rfl
    rw [price,expand,price,trace]
    have same : (restrict j active).task.read q w = j.task.read q w := rfl
    rw [same]
    have shift {x y : Nat} {P : Prop} (eq : x ≤ b - fee j.task q ↔ y ≤ b - fee j.task q ∧ P) :
        fee j.task q + x ≤ b ↔ fee j.task q + y ≤ b ∧ P := by
      constructor
      · intro ok
        obtain ⟨le,present⟩ := eq.mp (by omega)
        exact ⟨by omega,present⟩
      · rintro ⟨le,present⟩
        have := eq.mpr ⟨by omega,present⟩
        omega
    by_cases yes : active q = true
    · rw [if_pos yes]
      cases read : j.task.read q w
      · simp only [Bool.false_eq_true,if_false,List.forall_mem_cons,yes,true_and]
        have := il (b-fee j.task q) (by omega)
        exact shift this
      · simp only [if_true,List.forall_mem_cons,yes,true_and]
        have := ir (b-fee j.task q) (by omega)
        exact shift this
    · rw [if_neg yes,List.forall_mem_cons]
      constructor
      · intro impossible; omega
      · rintro ⟨_,ne,_⟩
        contradiction

theorem authorized {j : Job W Q A} {active : Q → Bool} {p : Plan Q A} {v : Nat}
    (all : Full j.task) (answer : solve (restrict j active) = some (v,p))
    {w : W} (occurs : w ∈ j.cases) :
    ∀ q, q ∈ trace j.task w p → active q = true := by
  have ok := (job_exact (restrict_full j active all)).sound _ _ answer
  exact ((restriction j active p w _ (Nat.le_refl _)).mp (ok.1 w occurs).2).2

end Delegation.Portfolio
