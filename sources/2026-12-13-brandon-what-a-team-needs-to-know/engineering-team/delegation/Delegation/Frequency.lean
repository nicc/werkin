import Delegation.Freedom

/-!
An exact rational bound on keeping a legacy order. A critical group
supplies its numerator (budget slack) and denominator (excess delay
from using the incumbent). The solver constructs a compensation
lottery for all remaining draws.
-/
namespace Delegation.Quota
open Completion Load Lottery Subset

structure Share (X : Type) where
  num : Nat
  den : Nat
  reason : Option (List X)

variable {X : Type} [DecidableEq X] (g : Suite X)
variable {p ws xs : List X} {u : X → Nat} {a b : Nat}

def Within (a b : Nat) (q : Share X) := a*q.den ≤ (a+b)*q.num
def whole (X : Type) : Share X := ⟨1,1,none⟩

def ratio (u : X → Nat) (p xs : List X) : Share X :=
  let paid := total xs (price g p)
  let base := need g xs
  let budget := total xs u
  if budget < paid then ⟨budget-base,paid-base,some xs⟩ else whole X

def Valid (q : Share X) := q.num ≤ q.den ∧ 0 < q.den
def select : List (Share X) → Share X
  | [] => whole X
  | q::qs =>
    let r := select qs
    if q.num * r.den ≤ r.num * q.den then q else r

def maximum (ws : List X) (u : X → Nat) (p : List X) :=
  select ((Experiment.subsets ws).map (ratio g u p))

omit [DecidableEq X] in
theorem unlimited (a b : Nat) : Within a b (whole X) := by simp [Within,whole]

omit [DecidableEq X] in
theorem chain {q r : Share X} (live : Valid q)
    (le : q.num*r.den ≤ r.num*q.den) (hit : Within a b q) : Within a b r := by
  apply Nat.le_of_mul_le_mul_right _ live.2
  calc
    _ = a*q.den*r.den := by ac_rfl
    _ ≤ (a+b)*q.num*r.den := Nat.mul_le_mul_right _ hit
    _ ≤ (a+b)*(r.num*q.den) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ le
    _ = _ := by rw [Nat.mul_assoc]

omit [DecidableEq X] in
theorem selected {qs : List (Share X)} (ok : ∀ q, q ∈ qs → Valid q) :
    Valid (select qs) ∧ (select qs = whole X ∨ select qs ∈ qs) ∧
    ∀ a b, Within a b (select qs) ↔ ∀ q, q ∈ qs → Within a b q := by
  induction qs with
  | nil => simp [select,unlimited,Valid,whole,Within]
  | cons q qs ih =>
    have valid := ok q List.mem_cons_self
    obtain ⟨live,source,below⟩ := ih (fun r mem => ok r (List.mem_cons_of_mem _ mem))
    rw [select]
    split
    · rename_i h
      refine ⟨valid,.inr List.mem_cons_self,?_⟩
      intro a b
      rw [List.forall_mem_cons,← below]
      exact ⟨fun hit => ⟨hit,chain valid h hit⟩,And.left⟩
    · rename_i h
      refine ⟨live,source.imp_right (List.mem_cons_of_mem _),?_⟩
      intro a b
      rw [List.forall_mem_cons,← below]
      exact ⟨fun hit => ⟨chain live (Nat.le_of_not_ge h) hit,hit⟩,And.right⟩

theorem number (ok : Legal g ws u) (sub : Part xs ws) (p : List X) :
    Valid (ratio g u p xs) := by
  have := ok _ sub
  simp only [ratio,Valid]
  split
  · simp only; omega
  · exact ⟨Nat.le_refl _,Nat.zero_lt_succ _⟩

theorem represents (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws u)
    (sub : Part xs ws) (a b : Nat) :
    Within a b (ratio g u p xs) ↔
      a*total xs (price g p) + b*need g xs ≤ (a+b)*total xs u := by
  have priced := bound g (order.symm.nodup clean)
    (show Part xs p from ⟨sub.1,fun _ m => order.symm.subset (sub.2 m)⟩)
  have regular := ok _ sub
  simp only [ratio]
  split
  · change a*(total xs (price g p)-need g xs) ≤ (a+b)*(total xs u-need g xs) ↔ _
    have high := Nat.mul_le_mul_left a priced
    have low := Nat.mul_le_mul_left (a+b) regular
    rw [Nat.add_mul (m := b) (k := need g xs)] at low
    rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul (m := b) (k := need g xs)]
    omega
  · rename_i h
    have lo := Nat.mul_le_mul_left a (Nat.le_of_not_gt h)
    have hi := Nat.mul_le_mul_left b regular
    rw [Nat.add_mul]
    exact ⟨fun _ => Nat.add_le_add lo hi,fun _ => unlimited _ _⟩

theorem spec (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws u) :
    let r := maximum g ws u p
    Valid r ∧ (r = whole X ∨ ∃ xs, Part xs ws ∧ r = ratio g u p xs) ∧
    ∀ a b, 0 < a+b → (Feasible g ws u p a b ↔ Within a b r) := by
  let qs := (Experiment.subsets ws).map (ratio g u p)
  have live : ∀ x, x ∈ qs → Valid x := by
    intro x h
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp h
    exact number _ ok (parts clean mem) p
  obtain ⟨valid,origin,sol⟩ := selected live
  refine ⟨valid,?_,?_⟩
  · rcases origin with eq|mem
    · exact .inl eq
    · obtain ⟨s,hs,eq⟩ := List.mem_map.mp mem
      exact .inr ⟨s,parts clean hs,eq.symm⟩
  intro a b pos
  rw [exact g clean order pos]
  refine Iff.trans ?_ (sol a b).symm
  constructor
  · intro h x hx
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hx
    exact (represents _ clean order ok (parts clean mem) _ _).mpr (h _ (parts clean mem))
  · intro all s sub
    obtain ⟨mem,eq⟩ := included clean sub
    have h := (represents _ clean order ok (parts clean mem) a b).mp
      (all _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
    rw [Sums.perm eq,Sums.perm eq,need_perm g eq] at h
    exact h

theorem sharp (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws u) :
    let r := maximum g ws u p
    Feasible g ws u p r.num (r.den-r.num) := by
  obtain ⟨⟨le,pos⟩,_,all⟩ := spec g clean order ok
  apply (all _ _ (by omega)).mpr
  unfold Within
  rw [Nat.add_sub_of_le le,Nat.mul_comm]
  exact Nat.le_refl _

end Delegation.Quota
