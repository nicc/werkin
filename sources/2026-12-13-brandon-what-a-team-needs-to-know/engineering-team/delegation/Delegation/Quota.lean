import Delegation.FastOrder
import Delegation.Barrier

/-!
How often can a team keep an incumbent order p with heterogeneous
expected detection targets? A reserved draw of probability a/(a+b)
leaves exactly one smaller scheduling problem. The residual law may
use p again. The question is a guaranteed minimum frequency.
-/
namespace Delegation.Quota
open Completion Load Lottery Subset

variable {X : Type} [DecidableEq X] (g : Suite X)
variable {p ws xs : List X} {a b : Nat} {u : X → Nat} {l : Deck X}

def times (b : Nat) : Suite X := ⟨g.time,b*g.scale⟩
def left (u : X → Nat) (p : List X) (a b : Nat) (i : X) :=
  (a+b)*u i - a*price g p i

def Feasible (ws : List X) (u : X → Nat) (p : List X) (a b : Nat) :=
  ∃ l : Deck X, 0 < size l ∧ Good l (fun r => r.Perm ws) ∧
    Meets g ws u (mix a b (point p) l)

def Condition (ws : List X) (u : X → Nat) (p : List X) (a b : Nat) :=
  ∀ xs, Part xs ws → a*total xs (price g p) + b*need g xs ≤ (a+b)*total xs u

def Fits (ws : List X) (u : X → Nat) (p : List X) (a b : Nat) :=
  ∀ i, i ∈ ws → a*price g p i ≤ (a+b)*u i

omit [DecidableEq X] in
theorem scaled (b : Nat) (xs : List X) :
    need (times g b) xs = b*need g xs := Nat.mul_assoc _ _ _

theorem order_price (b : Nat) (p : List X) (i : X) :
    price (times g b) p i = b*price g p i := by
  have eq : finish (times g b) i p = finish g i p := by
    induction p with
    | nil => rfl
    | cons x xs ih => rw [finish,finish,ih]; rfl
  rw [price,eq,price,fee,fee]
  simp only [times]
  ac_rfl

theorem ticket (a b : Nat) (p : List X) (l : Deck X) (i : X) :
    moment (mix a b (point p) l) (fun r => price g r i) =
      size l * (a*price g p i) + moment l (fun r => price (times g b) r i) := by
  rw [mixture,at_point,point_size,Nat.mul_one]
  have h : (fun r => price (times g b) r i) = (fun r => b * price g r i) :=
    funext (fun _ => order_price g _ _ _)
  rw [h,Lottery.left,Nat.mul_comm a (size l),Nat.mul_assoc]

omit [DecidableEq X] in
theorem goal (a b : Nat) (p : List X) (l : Deck X) (v : Nat) :
    size (mix a b (point p) l)*v = size l * ((a+b)*v) := by
  rw [mix_size,point_size,Nat.mul_one,Nat.mul_comm (a+b),Nat.mul_assoc]

theorem peel (hit : Meets g ws u (mix a b (point p) l))
    (live : 0 < size l) (valid : Good l (fun r => r.Perm ws)) :
    Fits g ws u p a b ∧ Meets (times g b) ws (left g u p a b) l := by
  have bound (i : X) (hi : i ∈ ws) := hit.target i hi
  have fit : Fits g ws u p a b := by
    intro i hi
    have h := bound i hi
    rw [ticket,goal] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) h) live
  refine ⟨fit,live,valid,?_⟩
  intro i hi
  have h := bound i hi
  rw [ticket,goal] at h
  rw [left,Nat.mul_sub]; omega

theorem install (order : p.Perm ws) (pos : 0 < a+b)
    (fit : Fits g ws u p a b) (done : Meets (times g b) ws (left g u p a b) l) :
    Meets g ws u (mix a b (point p) l) := by
  refine ⟨?_,mix_good (point_good order) done.valid,?_⟩
  · rw [mix_size,point_size,Nat.mul_one]; exact Nat.mul_pos pos done.live
  intro i hi
  rw [ticket,goal]
  have h := done.target i hi
  apply Nat.le_trans (Nat.add_le_add_left h _)
  rw [← Nat.mul_add,left,Nat.add_sub_of_le (fit i hi)]
  exact Nat.le_refl _

theorem accounting (fit : Fits g ws u p a b) (sub : Part xs ws) :
    a*total xs (price g p) + total xs (left g u p a b) = (a+b)*total xs u := by
  rw [← Sums.left,← Sums.add,← Sums.left]
  exact Sums.congr (fun i hi => Nat.add_sub_of_le (fit i (sub.2 hi)))

theorem conditions : Condition g ws u p a b ↔
    Fits g ws u p a b ∧ Legal (times g b) ws (left g u p a b) := by
  constructor
  · intro h
    have fit : Fits g ws u p a b := by
      intro i hi
      have one := h _ (single hi)
      simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at one
      omega
    refine ⟨fit,?_⟩
    intro xs sub
    have bound := h _ sub
    rw [← accounting g fit sub] at bound
    rw [scaled]; omega
  · rintro ⟨fit,legal⟩ xs sub
    have bound := legal xs sub
    rw [scaled] at bound
    rw [← accounting g fit sub]
    exact Nat.add_le_add_left bound _

theorem exact (clean : ws.Nodup) (order : p.Perm ws) (pos : 0 < a+b) :
    Feasible g ws u p a b ↔ Condition g ws u p a b := by
  rw [conditions]
  constructor
  · rintro ⟨q,live,valid,hit⟩
    have ⟨fit,done⟩ := peel _ hit live valid
    exact ⟨fit,necessary _ clean done⟩
  · rintro ⟨fit,legal⟩
    have done := assembled _ (Nat.le_refl _) clean legal
    exact ⟨_,done.live,done.valid,install g order pos fit done⟩

end Delegation.Quota
