import Delegation.Frequency
import Delegation.Relax

/-!
Construct the actual draw distribution at the largest guaranteed
frequency for the incumbent. Multiplying weights by a common factor
or merging duplicate orders does not change the interpretation.
-/
namespace Delegation.Quota
open Completion Load Lottery Subset

variable {X : Type} [DecidableEq X] (g : Suite X)
variable {p ws : List X} {u : X → Nat} {a b : Nat}

def deploy (ws : List X) (u : X → Nat) (p : List X) (a b : Nat) :=
  let other := build (times g b) ws.length ws (left g u p a b)
  mix a b (point p) other

theorem launch (clean : ws.Nodup) (order : p.Perm ws)
    (pos : 0 < a+b) (feasible : Feasible g ws u p a b) :
    Meets g ws u (deploy g ws u p a b) := by
  obtain ⟨fit,legal⟩ := (conditions _).mp ((exact g clean order pos).mp feasible)
  exact install g order pos fit (assembled _ (Nat.le_refl _) clean legal)

def ramp (ws : List X) (u : X → Nat) (p : List X) :=
  let q := maximum g ws u p
  deploy g ws u p q.num (q.den-q.num)

theorem deployed (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws u) :
    Meets g ws u (ramp g ws u p) := by
  have valid := (spec _ clean order ok).1
  unfold Valid at valid
  exact launch g clean order (by omega) (sharp _ clean order ok)

def count (p : List X) (l : Deck X) := moment l (fun q => if q = p then 1 else 0)

theorem attained (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws u) :
    let q := maximum g ws u p
    let l := ramp g ws u p
    q.num*size l ≤ q.den*count p l := by
  let q := maximum g ws u p
  let k := q.den - q.num
  let other := build (times g k) ws.length ws (left g u p q.num k)
  have sum : q.num + k = q.den := Nat.add_sub_of_le (spec _ clean order ok).1.1
  change q.num*size (mix q.num k (point p) other) ≤ q.den*count p (mix q.num k (point p) other)
  rw [mix_size,count,mixture,at_point,point_size,Nat.mul_one,sum,if_pos rfl,Nat.mul_one,Nat.mul_add]
  rw [← Nat.mul_assoc q.num q.den,Nat.mul_comm q.num q.den,Nat.mul_assoc]
  exact Nat.le_add_right _ _


theorem limited (p : List X) (l : Deck X) : count p l ≤ size l := by
  apply Lottery.le
  intro r _
  split <;> decide

theorem use_bound (clean : ws.Nodup) (p : List X) {l : Deck X} (done : Meets g ws u l) :
    Condition g ws u p (count p l) (size l - count p l) := by
  let part := fun r : List X => if r = p then 1 else 0
  intro xs sub
  have high : moment l (fun r => total xs (price g r)) ≤ size l * total xs u := by
    rw [average,← Sums.left]
    exact mono (fun i mem => done.target i (sub.2 mem))
  have low : moment l (fun r => part r * total xs (price g p) + need g xs) ≤
      moment l (fun r => total xs (price g r) + part r * need g xs) := by
    apply Lottery.le
    intro r mem
    have perm := done.valid r mem
    have h := bound g (perm.symm.nodup clean)
      (show Part xs r.2 from ⟨sub.1,fun _ h => perm.symm.subset (sub.2 h)⟩)
    by_cases e : r.2 = p
    · simp [part,e]
    · simp [part,e,h]
  rw [Lottery.add,Lottery.add,Lottery.right,Lottery.right,constant] at low
  have le := limited p l
  rw [Nat.add_sub_of_le le,Nat.sub_mul]
  have extra := Nat.mul_le_mul_right (need g xs) le
  change count p l * total xs (price g p) + size l * need g xs ≤
    moment l (fun r => total xs (price g r)) + count p l * need g xs at low
  omega

theorem best_share (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws u)
    {l : Deck X} (done : Meets g ws u l) :
    let q := maximum g ws u p
    q.den*count p l ≤ q.num*size l := by
  have eq := Nat.add_sub_of_le (limited p l)
  have live : 0 < count p l + (size l - count p l) := by rw [eq]; exact done.live
  have h := ((spec g clean order ok).2.2 _ _ live).mp
    ((exact g clean order live).mpr (use_bound g clean p done))
  rw [Within,eq,Nat.mul_comm,Nat.mul_comm (size l)] at h
  exact h

theorem optimal (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws u) :
    let q := maximum g ws u p
    let l := ramp g ws u p
    q.den*count p l = q.num*size l :=
  Nat.le_antisymm (best_share g clean order ok (deployed g clean order ok)) (attained g clean order ok)

end Delegation.Quota
