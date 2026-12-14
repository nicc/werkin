import Delegation.Corners
import Delegation.Routing

/-!
Full utilization changes which facts the next shift must be able to
recover. An acceptable report can forget the outcome, the worker's
internal reasoning and the event itself. Its public value must still
determine the complete charge vector.
-/
namespace Delegation.Settlement
open Pareto Linear Balances

variable {k : Nat} {W S Z : Type} (j : Job k W S Z)
def Tight := ∀ s w, mass (j.charge s w) + j.flexible = mass j.credit

def Decodes := ∃ s, ∃ f : Z → Cost k, ∀ w, f (j.report s w) = j.charge s w

def Distinguishes := ∃ s, ∀ u v, j.report s u = j.report s v → j.charge s u = j.charge s v

theorem equal {x y : Cost k} (le : Le x y) (same : mass x = mass y) : x = y := by
  have eq := consume le
  funext i
  have lt : y i - x i ≤ mass (minus y x) := Sums.item (minus y x) (Counting.all_fin i)
  have := le i
  omega

theorem observed_cost {M : Type} (tight : Tight j) {a : Team k M S Z} {m : M}
    (safe : Safe j a 1 m (zero k)) (w : W) :
    minus j.credit (a.assign m (j.report (a.choose m) w)) = j.charge (a.choose m) w := by
  obtain ⟨bill,le,_⟩ := safe w
  have here := tight (a.choose m) w
  have below : Le (use j a m w) j.credit := by
    intro i
    simpa [zero,plus] using le i
  have eq := equal below (by rw [use,add,bill]; exact here)
  funext i
  rw [minus,← congrFun eq i]
  exact Nat.add_sub_cancel _ _

theorem recovery (bound : Bounded j) (tight : Tight j) (s : S) (w : W) (x : Cost k) :
    Lasts j x ↔ Decodes j := by
  rw [one_cycle j bound s w x]
  constructor
  · rintro ⟨M,a,m,ok⟩
    exact ⟨a.choose m,fun z => minus j.credit (a.assign m z),observed_cost j tight ok⟩
  · rintro ⟨q,f,eq⟩
    let a : Team k Unit S Z := ⟨fun _ => q,fun _ z => fill (minus j.credit (f z)) j.flexible,
      fun _ _ => ()⟩
    refine ⟨Unit,a,(),?_⟩
    intro u
    have h := bound q u
    have sum := consume h
    have := tight q u
    change mass (fill (minus j.credit (f (j.report q u))) j.flexible) = j.flexible ∧
      Le (plus (j.charge q u) (fill (minus j.credit (f (j.report q u))) j.flexible))
        (plus (zero k) j.credit) ∧ _
    rw [eq]
    refine ⟨sufficient (by omega),?_,trivial⟩
    intro i
    have paid := fits (minus j.credit (j.charge q u)) j.flexible i
    have li := h i
    change fill (minus j.credit (j.charge q u)) j.flexible i ≤ j.credit i - j.charge q u i at paid
    simp only [plus,zero]; omega

theorem information : Decodes j ↔ Distinguishes j := by
  constructor
  · rintro ⟨q,f,eq⟩
    exact ⟨q,fun u v h => (eq u).symm.trans ((congrArg f h).trans (eq v))⟩
  · classical
    rintro ⟨q,good⟩
    let out := fun z => if h : ∃ u, j.report q u = z then j.charge q (Classical.choose h) else zero k
    refine ⟨q,out,?_⟩
    intro u
    have hit : ∃ w, j.report q w = j.report q u := ⟨u,rfl⟩
    rw [show out _ = _ from dif_pos hit]
    exact good _ _ (Classical.choose_spec hit)

theorem at_capacity (bound : Bounded j) (tight : Tight j) (s : S) (w : W) (x : Cost k) :
    Lasts j x ↔ Distinguishes j := (recovery j bound tight s w x).trans (information j)

theorem runout (bound : Bounded j) (tight : Tight j) (s : S) (w : W)
    (hidden : ¬ Distinguishes j) (x : Cost k) : ¬ Possible j (mass x + 1) x := by
  obtain ⟨r,sharp⟩ := exists_sharp j bound s w
  have ne : ¬ Lasts j x := fun h => hidden ((at_capacity j bound tight s w x).mp h)
  have need : 1 ≤ deficit j r := by
    rw [threshold _ sharp] at ne
    unfold deficit
    omega
  intro ok
  have min := necessary _ sharp.1 ok
  have big := Nat.mul_le_mul_left (mass x + 1) need
  rw [Nat.mul_one] at big
  omega

end Delegation.Settlement
