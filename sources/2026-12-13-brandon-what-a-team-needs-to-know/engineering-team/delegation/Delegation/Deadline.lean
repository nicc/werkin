import Delegation.Diagnosis

/-!
An all-clear case and n possible single fault sites. A time limit
creates an arbitrarily large minimal obstruction with only two actions.
-/
namespace Delegation.Deadline
open Planner Acquire Conflict

def task (n : Nat) : Task (Option (Fin n)) (Fin n) Bool where
  probes := List.finRange n
  actions := [false,true]
  ok w a := w.isSome == a
  read q w := decide (w = some q)
  extra _ := 0

def cases (n : Nat) : List (Option (Fin n)) :=
  none :: (List.finRange n).map some

theorem all_cases {n : Nat} (w : Option (Fin n)) : w ∈ cases n := by
  cases w with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,Counting.all_fin _,rfl⟩)

theorem full (n : Nat) : Full (task n) :=
  ⟨fun a => by cases a <;> simp [task],Counting.all_fin⟩

theorem unavoidable {n b : Nat} {p : Plan (Fin n) Bool} (works : Works (task n) (cases n) b p) :
    n ≤ b := by
  have background := (works none (all_cases _)).1
  have every : ∀ q : Fin n, q ∈ trace (task n) none p := by
    intro q
    apply must_read _ (y := some q)
    · have anomaly := (works (some q) (all_cases _)).1
      change (false == action (task n) none p) = true at background
      change (true == action (task n) (some q) p) = true at anomaly
      rw [← beq_iff_eq.mp background,← beq_iff_eq.mp anomaly]
      decide
    · intro i ne
      simp [task,Ne.symm ne]
  have count : (List.finRange n).length ≤ (trace (task n) none p).length := by
    apply distinct_witness (· = ·) (Counting.distinct_fin n)
    exact fun x _ => ⟨x,every x,rfl,fun y _ ne => ne⟩
  have cost := (works none (all_cases _)).2
  rw [List.length_finRange] at count
  rw [price_eq_trace] at cost
  have eq (xs : List (Fin n)) : (xs.map (fee (task n))).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons q xs ih => rw [List.map_cons,List.sum_cons,ih]; simp [fee,task,Nat.add_comm]
  rw [eq] at cost
  omega

def scan {n : Nat} : List (Fin n) → Plan (Fin n) Bool
  | [] => .stop false
  | i::is => .ask i (scan is) (.stop true)

theorem scan_spec {n : Nat} (qs : List (Fin n)) (w : Option (Fin n)) :
    price (task n) w (scan qs) ≤ qs.length ∧
    (action (task n) w (scan qs) = true ↔ ∃ i, i ∈ qs ∧ w = some i) := by
  induction qs with
  | nil => simp [scan,price,action]
  | cons q qs ih =>
    by_cases h : w = some q
    · simp [scan,price,action,task,fee,h]
    · have e : (task n).read q w = false := by simp [task,h]
      rw [scan,price,action,e]
      simp only [Bool.false_eq_true,if_false,List.length_cons]
      refine ⟨?_,?_⟩
      · change 1 + _ ≤ _
        omega
      · rw [ih.2]
        constructor
        · rintro ⟨x,mem,eq⟩; exact ⟨x,List.mem_cons_of_mem _ mem,eq⟩
        · rintro ⟨x,mem,eq⟩
          exact ⟨x,(List.mem_cons.mp mem).resolve_left (fun e => h (e ▸ eq)),eq⟩

theorem scan_works {n : Nat} (qs : List (Fin n)) (ws : List (Option (Fin n)))
    (covered : ∀ i, some i ∈ ws → i ∈ qs) : Works (task n) ws qs.length (scan qs) := by
  intro w hw
  obtain ⟨priceBound,ok⟩ := scan_spec qs w
  refine ⟨?_,priceBound⟩
  change (w.isSome == _) = true
  cases w with
  | none =>
    have no : action (task n) none (scan qs) ≠ true := by simp [ok]
    exact beq_iff_eq.mpr (Bool.eq_false_iff.mpr no).symm
  | some i => exact beq_iff_eq.mpr (ok.mpr ⟨i,covered i hw,rfl⟩).symm

theorem all_needed {n : Nat} (pos : 0 < n) :
    Minimal (possible (task n) (n-1)) (cases n) := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨p,works⟩ := (possible_iff (full n) _ _).mp ok
    have := unavoidable works
    omega
  · rintro ys _ ⟨w,_,missing⟩
    apply (possible_iff (full n) _ _).mpr
    cases w with
    | none =>
      refine ⟨.stop true,?_⟩
      intro x hx
      cases x with
      | none => contradiction
      | some i => exact ⟨rfl,Nat.zero_le _⟩
    | some i =>
      let qs := (List.finRange n).erase i
      have len : qs.length = n-1 := by
        unfold qs; rw [List.length_erase_of_mem (Counting.all_fin i),List.length_finRange]
      have cover (j : Fin n) (mem : some j ∈ ys) : j ∈ qs :=
        (List.mem_erase_of_ne (show j ≠ i from fun eq => missing (eq ▸ mem))).mpr (Counting.all_fin _)
      exact ⟨_,len ▸ scan_works qs ys cover⟩

theorem one_more (n : Nat) :
    (cases n).length = n+1 ∧ possible (task n) n (cases n) = true := by
  refine ⟨by simp [cases],?_⟩
  apply (possible_iff (full n) _ _).mpr
  have ok := scan_works (List.finRange n) (cases n) (fun i _ => Counting.all_fin i)
  rw [List.length_finRange] at ok
  exact ⟨_,ok⟩

end Delegation.Deadline
