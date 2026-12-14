import Delegation.Settlement

/-!
A matching rule acts on a conservative balance, with no dependence on
the actual hidden event. At a sustainable rate it can discard surplus
and forget every previous job.
-/
namespace Delegation.Settlement
open Pareto Linear Balances

variable {k : Nat} {W S Z : Type} (j : Job k W S Z)
variable {s : S} {box : Z → Cost k} {n r : Nat} {x : Cost k}

def room (box : Z → Cost k) (b : Cost k) (z : Z) :=
  minus (plus b j.credit) (box z)

def allocate (s : S) (box : Z → Cost k) : Team k (Cost k) S Z where
  choose _ := s
  assign b z := fill (room j box b z) j.flexible
  update b z := minus (room j box b z) (fill (room j box b z) j.flexible)

theorem sustainable_step (bound : Upper j s box r) {b : Cost k} (le : Le b x)
    (stock : (n+1) * deficit j r ≤ mass b) (w : W) :
    let a := allocate j s box
    let z := j.report s w
    mass (a.assign b z) = j.flexible ∧
    Le (use j a b w) (plus x j.credit) ∧
    n * deficit j r ≤ mass (a.update b z) ∧
    Le (a.update b z) (minus (plus x j.credit) (use j a b w)) := by
  let z := j.report s w
  let p := room j box b z
  have fit : Le (box z) (plus b j.credit) := transitive (bound.1 z).1 (refill _ _)
  have eq : mass p + mass (box z) = mass b + mass j.credit := (consume fit).trans (add _ _)
  have need : n * deficit j r + j.flexible ≤ mass p := by
    rw [Nat.succ_mul] at stock
    have small := (bound.1 z).2
    have aux : j.flexible + r ≤ deficit j r + mass j.credit := by unfold deficit; omega
    omega
  have charge : mass (fill p j.flexible) = j.flexible := sufficient (by omega)
  have paid : Le (fill p j.flexible) p := fits _ _
  refine ⟨charge,?_,?_,?_⟩
  · intro i
    have a := le i
    have g := bound.2 w i
    have h := fit i
    have f := paid i
    change j.charge s w i + fill p j.flexible i ≤ x i + j.credit i
    change fill p j.flexible i ≤ b i + j.credit i - box (j.report s w) i at f
    change box (j.report s w) i ≤ b i + j.credit i at h
    omega
  · have after := consume paid
    change _ ≤ mass (minus p (fill p j.flexible))
    omega
  · intro i
    have a := le i
    have g := bound.2 w i
    change (b i + j.credit i - box (j.report s w) i) - fill p j.flexible i ≤
      x i + j.credit i - (j.charge s w i + fill p j.flexible i)
    omega

theorem allocated (bound : Upper j s box r) {b : Cost k} (le : Le b x)
    (stock : n * deficit j r ≤ mass b) : Safe j (allocate j s box) n b x := by
  induction n generalizing b x with
  | zero => trivial
  | succ n ih =>
    intro w
    obtain ⟨a,h,d,p⟩ := sustainable_step j bound le stock w
    exact ⟨a,h,ih p d⟩

def stationary (s : S) (box : Z → Cost k) : Team k Unit S Z where
  choose _ := s
  assign _ z := fill (room j box (zero k) z) j.flexible
  update _ _ := ()

theorem forever (bound : Upper j s box r) (slack : j.flexible + r ≤ mass j.credit)
    (n : Nat) (x : Cost k) : Safe j (stationary j s box) n () x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    intro w
    have le : Le (zero k) x := fun _ => Nat.zero_le _
    have ok : (0+1)*deficit j r ≤ mass (zero k) := by simp [deficit,Nat.sub_eq_zero_of_le slack]
    obtain ⟨a,h,_⟩ := sustainable_step j bound le ok w
    exact ⟨a,h,ih _⟩

theorem exact (sharp : Sharp j r) (n : Nat) (x : Cost k) :
    Possible j n x ↔ n * (j.flexible + r - mass j.credit) ≤ mass x := by
  refine ⟨necessary j sharp.1,?_⟩
  obtain ⟨s,box,bound⟩ := sharp.2
  exact fun ok => ⟨_,_,_,allocated j bound (reflexive x) ok⟩

theorem threshold (sharp : Sharp j r) (x : Cost k) :
    Lasts j x ↔ j.flexible + r ≤ mass j.credit := by
  constructor
  · rintro ⟨_,a,i,all⟩
    have h := forced j sharp.1 (live _ (all (mass x+1)))
    apply Classical.byContradiction
    intro bad
    have one : 1 ≤ deficit j r := by unfold deficit; omega
    have := Nat.mul_le_mul_left (mass x+1) one
    rw [Nat.mul_one] at this; omega
  · intro slack
    obtain ⟨s,box,bound⟩ := sharp.2
    exact ⟨Unit,_,(),fun n => forever j bound slack n x⟩

theorem no_memory (sharp : Sharp j r) (x : Cost k) :
    Lasts j x ↔ ∃ a : Team k Unit S Z, ∀ n y, Safe j a n () y := by
  constructor
  · intro h
    obtain ⟨s,box,bound⟩ := sharp.2
    exact ⟨_,forever j bound ((threshold j sharp x).mp h)⟩
  · rintro ⟨a,all⟩
    exact ⟨Unit,a,(),fun n => all n x⟩

end Delegation.Settlement
