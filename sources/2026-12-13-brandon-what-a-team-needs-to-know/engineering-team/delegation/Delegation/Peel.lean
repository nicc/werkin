import Delegation.Transfer

/-! Solve a tight group, deduct exactly its duration from all later
targets, and concatenate the sampled schedules. -/
namespace Delegation.Completion
open Load Subset Lottery

variable {X : Type} [DecidableEq X] (g : Suite X)
variable {ws xs : List X} {u : X → Nat} {i j : X} {d : Nat}

theorem leave (ok : Legal g ws u) (part : Part xs ws)
    (spent : total xs u = need g xs)
    {ys : List X} (sub : Part ys (rest ws xs)) :
    need g ys + total ys (fun a => fee g a (duration g xs)) ≤ total ys u := by
  have joint := ok _ (joined part sub)
  rw [join,Sums.append,spent,Nat.add_assoc] at joint
  exact Nat.le_of_add_le_add_left joint

theorem delay_ok (ok : Legal g ws u) (part : Part xs ws)
    (spent : total xs u = need g xs) (i : X) (hi : i ∈ rest ws xs) :
    fee g i (duration g xs) ≤ u i := by
  have joint := leave g ok part spent (single hi)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at joint
  omega

theorem later_legal (ok : Legal g ws u) (part : Part xs ws)
    (spent : total xs u = need g xs) :
    Legal g (rest ws xs) (delay g xs u) := by
  intro ys sub
  have eq : total ys (delay g xs u) + total ys (fun a => fee g a (duration g xs)) =
      total ys u := by
    rw [← Sums.add]
    exact Sums.congr (fun a h => Nat.sub_add_cancel (delay_ok g ok part spent a (sub.2 h)))
  have goal := leave g ok part spent sub
  rw [← eq] at goal
  exact Nat.le_of_add_le_add_right goal

def piece (go : List X → (X → Nat) → Deck X) (ws : List X) (u : X → Nat)
    (i j : X) (c : Nat × List X) :=
  let v := shift u i j c.1
  sequence (go c.2 v) (go (rest ws c.2) (delay g c.2 v))

def Smaller (go : List X → (X → Nat) → Deck X) (ws : List X) :=
  ∀ xs, xs.length < ws.length → xs.Nodup → ∀ u, Legal g xs u → Meets g xs u (go xs u)

theorem peel {go : List X → (X → Nat) → Deck X} (sub : Smaller g go ws)
    (clean : ws.Nodup) (ok : Legal g ws u) (mem : j ∈ ws)
    {c : Nat × List X} (h : Cut g ws u i j c.1 c.2) :
    Meets g ws (shift u i j c.1) (piece g go ws u i j c) := by
  have side := h.part
  have ⟨left,right⟩ := smaller clean side h.contains mem h.excludes
  have legal := still_legal g ok h
  have done := tight g ok h
  exact serial g (partition clean side) clean
    (sub _ left side.1 _ (monotone g legal side))
    (sub _ right (remaining clean c.2).1 _ (later_legal g legal side done))
    (delay_ok g legal side done)

theorem unchanged (u : X → Nat) (i j : X) : shift u i j 0 = u := by
  funext x; simp [shift,spike]

def combine (go : List X → (X → Nat) → Deck X) (ws : List X) (u : X → Nat) (i j : X) :=
  let l := extreme g ws u i j
  let left := piece g go ws u i j l
  if l.1 = 0 then left else
    let r := extreme g ws u j i
    let right := piece g go ws u j i r
    if r.1 = 0 then right else mix r.1 l.1 left right

theorem combined {go : List X → (X → Nat) → Deck X} (sub : Smaller g go ws)
    (clean : ws.Nodup) (ok : Legal g ws u) (hi : i ∈ ws) (hj : j ∈ ws) (ne : i ≠ j) :
    Meets g ws u (combine g go ws u i j) := by
  have a := selected g clean u hi ne
  have b := selected g clean u hj (Ne.symm ne)
  have l := peel g sub clean ok hj a
  have r := peel g sub clean ok hi b
  unfold combine
  dsimp only
  split
  · rename_i eq
    rw [eq,unchanged] at l
    exact l
  · split
    · rename_i eq
      rw [eq,unchanged] at r
      exact r
    · exact blend g l r (by omega) (fun x =>
        Nat.le_of_eq (reverse (fits g a) (fits g b) x))

end Delegation.Completion
