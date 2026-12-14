import Delegation.LabelCost

/-!
A matching construction. With no active countdown the worker cycles
through r+1 positions in silence. A pulse starts a separate countdown.
Only the latter can trigger a cleanup during a run of zeros.
-/
namespace Delegation.Blink
open Beacon Notice

variable {n r m : Nat} {w : Wave}

def origin (n r : Nat) := ((r+1)*(n-r) - (n-r)) % (r+1)

theorem origin_ok (n r : Nat) : (origin n r + (n-r)) % (r+1) = 0 := by
  have le : n-r ≤ (r+1)*(n-r) := by rw [Nat.succ_mul]; omega
  rw [origin,Nat.mod_add_mod,Nat.sub_add_cancel le,Nat.mul_mod_right]

def phase (r i : Nat) := if i ≤ r then i else i-r
def armed (r i : Nat) (b : Bool) := decide (r < i) || b
def code (n r i : Nat) (b : Bool) :=
  if armed r i b then
    if phase r i < r then r + (phase r i + 1) else origin n r
  else (i+1) % (r+1)

theorem code_lt (room : 2*r+1 ≤ m) (n i : Nat) (b : Bool) :
    code n r i b < m := by
  rw [code]
  have : (i+1)%(r+1) < r+1 := Nat.mod_lt _ (by omega)
  have : origin n r < r+1 := Nat.mod_lt _ (Nat.zero_lt_succ _)
  split <;> (try split) <;> omega

def worker (n : Nat) (room : 2*r+1 ≤ m) : Reader (Fin m) where
  emit i b := armed r i.val b && decide (phase r i.val = r)
  move i b := ⟨code n r i.val b,code_lt room _ _ _⟩

def zero (room : 2*r+1 ≤ m) : Fin m := ⟨0,by omega⟩

def place (n : Nat) (room : 2*r+1 ≤ m) (w : Wave) (i : Nat) :=
  (run (blind (worker n room)) (zero room) w i).val

theorem advancing (n : Nat) (room : 2*r+1 ≤ m) (w : Wave) (i : Nat) :
    place n room w (i+1) = code n r (place n room w i) (w i).isSome := rfl

theorem tracks (n : Nat) (room : 2*r+1 ≤ m) (w : Wave) (i : Nat) (le : i ≤ r) :
    (place n room w i = i ∧ ∀ j, j < i → w j = none) ∨
      (0 < i ∧ place n room w i = r+i) := by
  induction i with
  | zero => exact .inl ⟨rfl,fun j h => by omega⟩
  | succ i ih =>
    rw [advancing]
    rcases ih (by omega) with ⟨pos,absent⟩|⟨pos,eq⟩
    · rw [pos]
      cases e : w i with
      | none =>
        refine .inl ⟨?_,?_⟩
        · simp [code,phase,armed,show i ≤ r by omega,show ¬r < i by omega,
            Nat.mod_eq_of_lt (by omega : i+1<r+1)]
        · intro j hi
          by_cases atI : j = i
          · exact atI ▸ e
          · exact absent _ (by omega)
      | some a =>
        right
        simp [code,phase,armed,show i ≤ r by omega,show i < r by omega]
    · right
      rw [eq]
      simp [code,phase,show r+i-r=i by omega,armed,show r < r+i by omega,show ¬r+i ≤ r by omega,show i<r by omega]

theorem phase_ok (n : Nat) (room : 2*r+1 ≤ m) (w : Wave) (i : Nat) (le : i ≤ r) :
    phase r (place n room w i) = i := by
  rcases tracks n room w i le with ⟨eq,_⟩|⟨pos,eq⟩
  · simp [phase,eq,le]
  · simp [phase,show r+i-r=i by omega,eq,show ¬r+i ≤ r by omega]

theorem trigger (n : Nat) (room : 2*r+1 ≤ m) (valid : Legal r w) :
    armed r (place n room w r) (w r).isSome = true := by
  rcases tracks n room w r (Nat.le_refl _) with ⟨_,absent⟩|⟨pos,eq⟩
  · obtain ⟨i,le,here⟩ := valid.2
    by_cases earlier : i < r
    · rw [absent _ earlier] at here
      contradiction
    · have e : i = r := by omega
      subst i
      simp [armed,here]
  · simp [armed,eq,show r < r+r by omega]

theorem waiting (n : Nat) (room : 2*r+1 ≤ m) (valid : Legal r w) (j : Nat) :
    place n room w (r+1+j) = (origin n r+j) % (r+1) := by
  induction j with
  | zero =>
    have low : origin n r < r+1 := Nat.mod_lt _ (Nat.zero_lt_succ _)
    rw [Nat.add_zero,advancing,code,if_pos (trigger n room valid),
      phase_ok n room w r (by omega),if_neg (by omega),Nat.add_zero,Nat.mod_eq_of_lt low]
  | succ j ih =>
    have missed : w (r+1+j) = none := (valid.1 _).resolve_right (fun h => by omega)
    have lo : (origin n r+j)%(r+1) < r+1 := Nat.mod_lt _ (by omega)
    rw [← Nat.add_assoc,advancing,missed,ih,code,
      if_neg (by simp [armed]; omega),Nat.mod_add_mod,Nat.add_assoc]

theorem cycle_ok (n : Nat) (room : 2*r+1 ≤ m) :
    Works n r (blind (worker n room)) (zero room) := by
  intro w valid i bound
  change (armed r (place n room w i) (w i).isSome && decide (phase r (place n room w i) = r)) =
    decide (i=r)
  by_cases le : i ≤ r
  · rw [phase_ok _ _ _ _ le]
    by_cases eq : i = r
    · subst i
      rw [trigger n room valid]; simp
    · simp [eq]
  · have miss := (valid.1 i).resolve_right (fun h => le h.1)
    have small : place n room w i ≤ r := by
      rw [show i = r+1+(i-(r+1)) by omega,waiting _ _ valid]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.zero_lt_succ _))
    simp [armed,miss,show ¬r < place n room w i by omega,show i ≠ r by omega]

theorem reset (le : r ≤ n) (room : 2*r+1 ≤ m) (valid : Legal r w) :
    run (blind (worker n room)) (zero room) w (n+1) = zero room := by
  apply Fin.ext
  change place n room w (n+1) = 0
  rw [show n+1 = r+1+(n-r) by omega,waiting _ _ valid,origin_ok]

theorem success (le : r ≤ n) (room : 2*r+1 ≤ m) :
    Always n r (blind (worker n room)) (zero room) := by
  intro schedule legal j i hi
  have eq : Notice.laps n (blind (worker n room)) (zero room) schedule j = zero room := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Notice.laps,ih]
      exact reset le room (legal _)
  rw [eq]
  exact cycle_ok n room _ (legal _) i hi

end Delegation.Blink
