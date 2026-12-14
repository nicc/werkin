import Delegation.Guarantee

/-!
Choose a cyclic starting point with probability proportional to the
duration of the starting check. Finish the rest in a fixed circular
order. Only one weighted choice is required. The common expected
completion time equals the all-tests lower bound.
-/
namespace Delegation.Orbit
open Completion Lottery Load

variable {X : Type} (g : Suite X)
variable {pre ws : List X} {i : X}

def base (ws : List X) := duration g ws * duration g ws + squares g ws

def rotations (pre : List X) : List X → Deck X
  | [] => []
  | i::is => (g.time i,i::(is ++ pre))::rotations (pre ++ [i]) is

theorem length (ws pre : List X) : (rotations g pre ws).length = ws.length := by
  induction ws generalizing pre with
  | nil => rfl
  | cons i is ih => simp [rotations,ih]

theorem weight (ws pre : List X) : size (rotations g pre ws) = duration g ws := by
  induction ws generalizing pre with
  | nil => rfl
  | cons i is ih =>
    change g.time i * 1 + size (rotations g (pre ++ [i]) is) = g.time i + duration g is
    rw [ih,Nat.mul_one]

theorem all (pre ws : List X) :
    Good (rotations g pre ws) (fun row => row.Perm (ws ++ pre)) := by
  induction ws generalizing pre with
  | nil => intro _ mem; contradiction
  | cons i is ih =>
    intro z mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact .refl _
    · have h := ih (pre ++ [i]) z later
      rw [← List.append_assoc] at h
      exact h.trans List.perm_append_comm

theorem dur_cons (i : X) (ws : List X) :
    duration g (i::ws) = g.time i + duration g ws := rfl

theorem dur_last (ws : List X) (i : X) :
    duration g (ws ++ [i]) = duration g ws + g.time i := by
  unfold duration; rw [Sums.append]; simp [total]

theorem base_cons (i : X) (ws : List X) :
    base g (i::ws) = base g ws + 2 * g.time i * (g.time i + duration g ws) := by
  have sq : squares g (i::ws) = g.time i * g.time i + squares g ws := rfl
  rw [base,dur_cons,sq,base]
  simp only [Nat.two_mul,Nat.mul_add,Nat.add_mul,Nat.mul_comm (duration g ws) (g.time i)]
  ac_rfl

variable [DecidableEq X]

def cost (i : X) (pre ws : List X) := moment (rotations g pre ws) (finish g i)

theorem cons (i : X) (pre : List X) (j : X) (ws : List X) :
    cost g i pre (j::ws) =
      g.time j * finish g i ((j::ws) ++ pre) + cost g i (pre ++ [j]) ws := rfl

theorem past (here : i ∈ pre) (out : i ∉ ws) :
    2 * cost g i pre ws = base g ws + 2 * duration g ws * finish g i pre := by
  induction ws generalizing pre with
  | nil => simp [cost,rotations,moment,base,duration,squares,total]
  | cons j js ih =>
    have small : i ∉ js := fun m => out (List.mem_cons_of_mem _ m)
    have h := ih (List.mem_append.mpr (.inl here)) small (pre := pre ++ [j])
    rw [before g here] at h
    rw [cons,later g out,Nat.mul_add 2 _ (cost _ _ _ _),h,base_cons,dur_cons]
    simp only [Nat.mul_add,Nat.add_mul]; ac_rfl

theorem future (clean : (ws ++ pre).Nodup) (here : i ∈ ws) :
    2 * cost g i pre ws + 2 * duration g pre * finish g i ws =
      base g ws + 2 * duration g pre * duration g ws := by
  induction ws generalizing pre with
  | nil => contradiction
  | cons j js ih =>
    have notIn := (List.nodup_cons.mp clean).1
    have ne : j ∉ pre := fun m => notIn (List.mem_append.mpr (.inr m))
    have other : j ∉ js := fun m => notIn (List.mem_append.mpr (.inl m))
    rw [cons,before g here,base_cons,dur_cons,Nat.mul_add 2 _ (cost _ _ _ _)]
    by_cases eq : j = i
    · subst j
      have h := past g (pre := pre ++ [i]) (by simp) other
      rw [later g ne] at h
      rw [h]
      simp only [finish,if_pos rfl,Nat.add_zero,Nat.mul_add,Nat.add_mul]; ac_rfl
    · have rotated : (js ++ (pre ++ [j])).Nodup := by
        rw [← List.append_assoc]
        exact List.perm_append_comm.nodup (show ([j] ++ (js ++ pre)).Nodup from clean)
      have h := ih rotated ((List.mem_cons.mp here).resolve_left (Ne.symm eq))
      rw [dur_last] at h
      rw [finish,if_neg eq]
      apply Nat.add_right_cancel (m := 2 * (duration g pre + g.time j) * finish g i js)
      have sw (a b c d : Nat) : a+b+c+d = a+c+(b+d) := by omega
      rw [sw,h]
      simp only [Nat.mul_add,Nat.add_mul]; ac_rfl

theorem equal_time (clean : ws.Nodup) (here : i ∈ ws) :
    2 * moment (rotations g [] ws) (finish g i) = base g ws := by
  have h := future g (pre := []) (ws := ws) (by simpa) here
  simpa only [show duration g [] = 0 by rfl,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using h

end Delegation.Orbit
