import Delegation.Distributed

/-!
A release decision has a router, two reviewers and an initially
uninformed publisher. At triage the router selects which review counts.
At cross-check both reviewers have the same private fact. Every actor
must return the correct verdict. A message from a reviewer costs two
units on that reviewer's account.
-/
namespace Delegation.Mux
open Distributed Planner

inductive Who where
  | router
  | reviewer (i : Bool)
  | publisher
  deriving DecidableEq
open Who

structure Case where
  route : Bool
  first : Bool
  second : Bool

def value (x : Case) := if x.route then x.second else x.first
def repeatCase (v : Bool) : Case := ⟨false,v,v⟩

def job : Distributed.Work Case Who Bool Bool where
  view i x := match i with
    | router => x.route
    | reviewer false => x.first
    | reviewer true => x.second
    | publisher => false
  joint x f := [router,reviewer false,reviewer true,publisher].all (fun i => f i == value x)
  extra _ := 0

abbrev Policy := Distributed.Protocol Who Bool Bool
def Correct (p : Policy) (x : Case) :=
  (∀ i, output job x p i = value x) ∧ charge job x p ≤ 2

def toll (x : Case) (i : Bool) : Policy → Nat
  | .stop _ => 0
  | .ask q l r =>
    (if q.1 = reviewer i then 2 else 0) +
      if bit job q x then toll x i r else toll x i l

variable {p : Policy} {x y : Case}

theorem different (diff : value x ≠ value y) (a : Correct p x) (b : Correct p y) :
    transcript job x p ≠ transcript job y p := by
  intro h
  have eq := identical_inputs job h (i := publisher) rfl
  rw [a.1,b.1] at eq
  exact diff eq

theorem charged (diff : transcript job x p ≠ transcript job y p)
    (same : x.route = y.route) :
    ∃ i, job.view (reviewer i) x ≠ job.view (reviewer i) y ∧ 2 ≤ toll x i p := by
  induction p with
  | stop r => exact (diff rfl).elim
  | ask q l r il ir =>
    by_cases eq : bit job q x = bit job q y
    · cases ans : bit job q x with
      | false =>
        obtain ⟨i,d,h⟩ := il (by intro e; apply diff; simp [transcript,← eq,ans,e])
        exact ⟨i,d,by simp [toll,ans]; omega⟩
      | true =>
        obtain ⟨i,d,h⟩ := ir (by intro e; apply diff; simp [transcript,← eq,ans,e])
        exact ⟨i,d,by simp [toll,ans]; omega⟩
    · obtain ⟨who,f⟩ := q
      cases who with
      | router => exact (eq (congrArg f same)).elim
      | publisher => exact (eq rfl).elim
      | reviewer i =>
        exact ⟨i,fun e => eq (congrArg f e),by simp [toll]⟩

def flip (x : Case) : Case :=
  if x.route then ⟨true,x.first,!x.second⟩ else ⟨false,!x.first,x.second⟩

theorem forced (ok : ∀ x, Correct p x) (x : Case) : 2 ≤ toll x x.route p := by
  have neq : value x ≠ value (flip x) := by
    cases h : x.route <;> simp [flip,h,value]
  have eq : x.route = (flip x).route := by cases h : x.route <;> simp [flip,h]
  obtain ⟨i,d,h⟩ := charged (different neq (ok _) (ok _)) eq
  have id : i = x.route := by
    cases i <;> cases e : x.route <;> simp [job,flip,e] at d ⊢
  exact id ▸ h

theorem needed (ok : ∀ b, Correct p (repeatCase b)) (v : Bool) :
    ∃ i, 2 ≤ toll (repeatCase v) i p := by
  have neq : value (repeatCase v) ≠ value (repeatCase (!v)) := by simp [repeatCase,value]
  obtain ⟨i,_,h⟩ := charged (different neq (ok _) (ok _)) rfl
  exact ⟨_,h⟩

def answer (v : Bool) : Policy := .stop (fun _ _ => v)
def ask (i : Bool) : Policy := .ask (reviewer i,id) (answer false) (answer true)
def triage : Policy := .ask (router,id) (ask false) (ask true)

theorem triage_ok (x : Case) : Correct triage x := by
  cases x with
  | mk r a b =>
    cases r <;> cases a <;> cases b <;>
      simp [Correct,triage,ask,answer,output,charge,bit,job,value]

theorem check_ok (i b : Bool) : Correct (ask i) (repeatCase b) := by
  cases i <;> cases b <;> simp [Correct,ask,answer,output,charge,bit,job,value,repeatCase]

theorem triage_cost (i : Bool) (x : Case) :
    toll x i triage = if i = x.route then 2 else 0 := by
  cases i <;> cases e : x.route <;> simp [triage,toll,bit,job,e,ask,answer]

theorem check_cost (i j v : Bool) :
    toll (repeatCase v) i (ask j) = if i = j then 2 else 0 := by
  cases i <;> cases j <;> simp [ask,toll,answer]

end Delegation.Mux
