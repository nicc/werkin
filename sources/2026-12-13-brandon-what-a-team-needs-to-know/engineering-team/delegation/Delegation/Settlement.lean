import Delegation.Balances

/-!
Each cycle credits the accounts, pays a hidden bill, emits a report
and assigns a fixed amount of flexible work. The report can be
redesigned after every public history. The bill can be any function of
that choice and the new hidden event. Balances are never shown.

For a fixed report value, form the box of possible bills. The mass of
its upper corner is the capacity one must reserve before assigning
flexible work. A large box forces a linear lower bound over time, even
if no single bill reaches its corner.
-/
namespace Delegation.Settlement
open Pareto Linear Balances

structure Job (k : Nat) (W S Z : Type) where
  credit : Cost k
  flexible : Nat
  charge : S → W → Cost k
  report : S → W → Z

structure Team (k : Nat) (M S Z : Type) where
  choose : M → S
  assign : M → Z → Cost k
  update : M → Z → M

variable {k : Nat} {W S Z M : Type} (j : Job k W S Z)

def use (a : Team k M S Z) (m : M) (w : W) :=
  plus (j.charge (a.choose m) w) (a.assign m (j.report (a.choose m) w))

def Safe (a : Team k M S Z) : Nat → M → Cost k → Prop
  | 0,_,_ => True
  | n+1,m,x => ∀ w,
      let z := j.report (a.choose m) w
      mass (a.assign m z) = j.flexible ∧
      Le (use j a m w) (plus x j.credit) ∧
      Safe a n (a.update m z) (minus (plus x j.credit) (use j a m w))

def Possible (n : Nat) (x : Cost k) :=
  ∃ M : Type, ∃ a : Team k M S Z, ∃ m, Safe j a n m x

def Lasts (x : Cost k) :=
  ∃ M : Type, ∃ a : Team k M S Z, ∃ m, ∀ n, Safe j a n m x

def Upper (s : S) (box : Z → Cost k) (r : Nat) :=
  (∀ z, Le (box z) j.credit ∧ mass (box z) ≤ r) ∧
  ∀ w, Le (j.charge s w) (box (j.report s w))

def Lower (r : Nat) := ∀ s, ∃ w v, r ≤ mass v ∧ ∀ i,
  ∃ u, j.report s u = j.report s w ∧ v i ≤ j.charge s u i

def Sharp (r : Nat) := Lower j r ∧ ∃ s box, Upper j s box r

def deficit (r : Nat) := j.flexible + r - mass j.credit

variable {n r : Nat} {m : M} {x : Cost k} {a : Team k M S Z}

def Histories (a : Team k M S Z) (n : Nat) (m : M) (x : Cost k) :=
  (∃ y, Safe j a n m y) ∧ ∀ i, ∃ y, y i ≤ x i ∧ Safe j a n m y

theorem live (h : Safe j a n m x) : Histories j a n m x :=
  ⟨⟨_,h⟩,fun _ => ⟨_,Nat.le_refl _,h⟩⟩

theorem charge_step (bound : Lower j r) (ok : Histories j a (n+1) m x) :
    ∃ z y, Histories j a n (a.update m z) y ∧
      mass y + (j.flexible + r) ≤ mass x + mass j.credit := by
  obtain ⟨w,v,wide,corners⟩ := bound (a.choose m)
  let z := j.report (a.choose m) w
  let used := plus v (a.assign m z)
  let y := minus (plus x j.credit) used
  obtain ⟨t,safe⟩ := ok.1
  obtain ⟨required,_,after⟩ := safe w
  have each (i : Fin k) :
      used i ≤ plus x j.credit i ∧
      ∃ y', y' i ≤ y i ∧ Safe j a n (a.update m z) y' := by
    obtain ⟨u,same,cap⟩ := corners i
    obtain ⟨b,less,works⟩ := ok.2 i
    obtain ⟨_,can,next⟩ := works u
    have h := can i
    rw [same] at next
    refine ⟨?_,_,?_,next⟩
    · simp only [use,plus,same] at h
      change v i + a.assign m (j.report (a.choose m) w) i ≤ x i + j.credit i
      omega
    · simp only [minus,plus,use,same,y,used,z]; omega
  have afford : Le used (plus x j.credit) := fun i => (each i).1
  have eq := consume afford
  rw [add x,show mass used = mass v + j.flexible from
    (add v (a.assign m z)).trans (congrArg (mass v + ·) required)] at eq
  refine ⟨z,y,⟨⟨_,after⟩,fun i => (each i).2⟩,?_⟩
  change mass y + (mass v + j.flexible) = _ at eq
  omega

theorem forced (bound : Lower j r) (ok : Histories j a n m x) :
    n * deficit j r ≤ mass x := by
  by_cases enough : j.flexible + r ≤ mass j.credit
  · simp [deficit,Nat.sub_eq_zero_of_le enough]
  induction n generalizing m x with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,y,good,less⟩ := charge_step j bound ok
    have := ih good
    rw [Nat.succ_mul]
    have gap : deficit j r + mass j.credit = j.flexible + r :=
      Nat.sub_add_cancel (Nat.le_of_not_ge enough)
    omega

theorem necessary (bound : Lower j r) (ok : Possible j n x) :
    n * deficit j r ≤ mass x := by
  obtain ⟨_,_,_,safe⟩ := ok
  exact forced _ bound (live _ safe)

end Delegation.Settlement
