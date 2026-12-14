import Delegation.Subset

/-!
A serial diagnostic suite. Bounds and prices are integers scaled by a
common time denominator. For algebraic convenience a completion time
is charged twice the test duration times the common scale. The lower
bound for a coalition of tests is independent of their internal order.
-/
namespace Delegation.Completion
open Load Subset

structure Suite (X : Type) where
  time : X → Nat
  scale : Nat

variable {X : Type} (g : Suite X) {xs ys ws : List X} {i : X}

def duration (xs : List X) := total xs g.time
def squares (xs : List X) := total xs (fun j => g.time j * g.time j)
def need (xs : List X) := g.scale * (duration g xs * duration g xs + squares g xs)
def fee (i : X) (t : Nat) := 2 * g.scale * g.time i * t

def Legal (ws : List X) (b : X → Nat) :=
  ∀ xs, Part xs ws → need g xs ≤ total xs b

theorem need_perm (eq : xs.Perm ys) : need g xs = need g ys := by
  unfold need duration squares
  rw [Sums.perm eq g.time,Sums.perm eq (fun j => g.time j * g.time j)]

theorem join (xs ys : List X) :
    need g (xs ++ ys) =
      need g xs + need g ys + total ys (fun j => fee g j (duration g xs)) := by
  have rearrange (a b c d r : Nat) :
      r * ((a+b)*(a+b)+(c+d)) =
      r*(a*a+c) + r*(b*b+d) + 2*r*b*a := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.two_mul,Nat.mul_comm a b]
    ac_rfl
  have cross : total ys (fun j => fee g j (duration g xs)) =
      2*g.scale*duration g ys*duration g xs := by
    unfold fee duration
    rw [Sums.right,Sums.left]
  rw [cross,need]
  have p : duration g (xs ++ ys) = duration g xs + duration g ys := Sums.append _ _ _
  have q : squares g (xs ++ ys) = squares g xs + squares g ys := Sums.append _ _ _
  rw [p,q]
  exact rearrange _ _ _ _ _

theorem one (i : X) : need g [i] = fee g i (g.time i) := by
  simp [need,fee,duration,squares,total,Nat.mul_add,Nat.mul_assoc,Nat.two_mul,Nat.add_mul]

theorem nil : need g [] = 0 := by simp [need,duration,squares,total]

theorem monotone {b : X → Nat} (ok : Legal g ws b) (inSet : Part xs ws) :
    Legal g xs b := fun _ sub => ok _ (nested sub inSet)

variable [DecidableEq X]

def finish (i : X) : List X → Nat
  | [] => 0
  | j::js => g.time j + if j = i then 0 else finish i js

def price (xs : List X) (i : X) := fee g i (finish g i xs)

theorem before (hi : i ∈ xs) (ys : List X) :
    finish g i (xs ++ ys) = finish g i xs := by
  induction xs with
  | nil => contradiction
  | cons j js ih =>
    by_cases e : j = i
    · simp [finish,e]
    · simp [finish,e,ih ((List.mem_cons.mp hi).resolve_left (Ne.symm e))]

theorem later (hi : i ∉ xs) (ys : List X) :
    finish g i (xs ++ ys) = duration g xs + finish g i ys := by
  induction xs with
  | nil => simp [duration,total]
  | cons j js ih =>
    have h : i ≠ j ∧ i ∉ js := by simpa using hi
    have add : duration g (j::js) = g.time j + duration g js := rfl
    simp [finish,Ne.symm h.1,ih h.2,add,Nat.add_assoc]

theorem conserved (clean : xs.Nodup) :
    total xs (price g xs) = need g xs := by
  induction xs with
  | nil => rw [nil]; rfl
  | cons x xs ih =>
    obtain ⟨fresh,clean⟩ := List.nodup_cons.mp clean
    have eq (i) (mem : i ∈ xs) : price g (x::xs) i =
        price g xs i + fee g i (duration g [x]) := by
      have ne : x ≠ i := fun e => fresh (e.symm ▸ mem)
      simp [price,fee,finish,ne,duration,total,Nat.mul_add,Nat.add_comm]
    change price g (x::xs) x + total xs (price g (x::xs)) = need g ([x] ++ xs)
    rw [Sums.congr eq,Sums.add,ih clean,join,one]
    have h : price g (x::xs) x = fee g x (g.time x) := by simp [price,finish]
    rw [h,Nat.add_assoc]

theorem earlier {i : X} (mem : i ∈ xs) (sub : xs.Sublist ys) (clean : ys.Nodup) :
    finish g i xs ≤ finish g i ys := by
  induction sub with
  | slnil => contradiction
  | @cons xs ys x sub ih =>
    by_cases eq : x = i
    · subst x
      exact ((List.nodup_cons.mp clean).1 (sub.subset mem)).elim
    · rw [finish,if_neg eq]
      exact Nat.le_trans (ih mem (List.nodup_cons.mp clean).2) (Nat.le_add_left _ _)
  | @cons₂ xs ys x sub ih =>
    by_cases eq : x = i
    · simp [finish,eq]
    · simp [finish,eq,ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq)) (List.nodup_cons.mp clean).2]

theorem bound (clean : ws.Nodup) (sub : Part xs ws) :
    need g xs ≤ total xs (price g ws) := by
  let zs := retain ws xs
  have eq := (included clean sub).2
  have small : zs.Sublist ws := List.filter_sublist
  rw [← need_perm g eq,← Sums.perm eq,← conserved _ (small.nodup clean)]
  exact mono (fun i mem => Nat.mul_le_mul_left _ (earlier g mem small clean))

end Delegation.Completion
