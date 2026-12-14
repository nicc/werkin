import Delegation.CheckOrder

/-!
Concrete release experiment. Visual review takes six time units.
Relaunch and export checks take two each. The incumbent runs the
visual review first. It must still finish the full suite within ten.
-/
namespace Delegation.ReleaseOrder
open Completion Quota Detection

inductive Task where
  | visual
  | relaunch
  | exportCheck
  deriving DecidableEq

open Task

def suite : Suite Task := ⟨fun i => if i = visual then 6 else 2,1⟩
def order := [visual,relaunch,exportCheck]
def target (t : Nat) (i : Task) := if i = visual then 10 else t
def funds (t : Nat) := budget suite (target t)

theorem clean : order.Nodup := by decide

theorem bound (t a b : Nat) (pos : 0 < a+b) :
    Feasible suite order (funds t) order a b ↔
    6*a + 3*(a+b) ≤ t*(a+b) ∧ 8*a + 2*(a+b) ≤ t*(a+b) := by
  rw [Quota.exact suite clean (.refl _) pos]
  constructor
  · intro h
    have both := h [relaunch,exportCheck] ⟨by decide,by simp [order]⟩
    have last := h [exportCheck] (Subset.single (by simp [order]))
    change a*72 + b*24 ≤ (a+b)*(4*t+(4*t+0)) at both
    change a*40 + b*8 ≤ (a+b)*(4*t+0) at last
    simp only [Nat.add_zero,Nat.mul_add,Nat.mul_left_comm (a+b) 4 t,Nat.mul_comm (a+b) t] at both last
    rw [Nat.mul_add t]
    omega
  · intro h xs sub
    obtain ⟨member,p⟩ := Subset.included clean sub
    rw [← Sums.perm p,← Sums.perm p,← need_perm suite p]
    generalize Subset.retain order xs = ys at member ⊢
    simp [order,Experiment.subsets] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [price,fee,suite,finish,need,duration,squares,funds,budget,target,Load.total,order] <;>
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_left_comm a 4 t,Nat.mul_left_comm b 4 t,
        Nat.mul_comm a t,Nat.mul_comm b t] at * <;> omega


theorem feasible (t : Nat) : (∃ l, Fair suite order (target t) l ∧ Deadline suite l 10) ↔ 3 ≤ t := by
  have positive : ∀ i, i ∈ order → 0 < suite.time i := by
    intro i _; cases i <;> decide
  rw [both suite clean positive]
  constructor
  · rintro ⟨ok,_⟩
    have h := ok [relaunch,exportCheck] ⟨by decide,by simp [order]⟩
    change 24 ≤ 4*t+(4*t+0) at h
    omega
  · intro good
    have available := (bound t 0 1 (by decide)).mpr (by omega)
    obtain ⟨_,_,_,done⟩ := available
    exact ⟨Completion.necessary suite clean done,by decide⟩

theorem zero (a b : Nat) (pos : 0 < a+b) :
    Feasible suite order (funds 3) order a b ↔ a = 0 := by
  rw [bound _ _ _ pos]; omega

theorem one_sixth (a b : Nat) (pos : 0 < a+b) :
    Feasible suite order (funds 4) order a b ↔ 6*a ≤ a+b := by
  rw [bound _ _ _ pos]; omega

theorem at_four :
    Meets suite order (funds 4) (ramp suite order (funds 4) order) ∧
    6 * count order (ramp suite order (funds 4) order) =
      Lottery.size (ramp suite order (funds 4) order) := by
  obtain ⟨_,_,_,done⟩ := (one_sixth 1 5 (by decide)).mpr (by decide)
  have ok := Completion.necessary suite clean done
  refine ⟨deployed suite clean (.refl _) ok,?_⟩
  have eq := optimal suite clean (.refl _) ok
  have q : maximum suite order (funds 4) order = ⟨8,48,some [relaunch,exportCheck]⟩ := rfl
  dsimp only at eq
  rw [q] at eq
  dsimp only at eq
  omega

end Delegation.ReleaseOrder
