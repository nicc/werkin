import Delegation.Frames

/-!
A static list of boundaries with independent enumerative codes matches
every adaptive team starting with empty accounts. Long-run bit rates
can be certified by a lower supporting slope on individual frame sizes.
-/
namespace Delegation.Frames
open Pareto Linear Balances Batch

variable {k n limit jobs bits : Nat}

def payment (k n : Nat) (z : Bits (price k n)) :=
  minus (spread (k+1) n) (read k n (price k n) z)

def install (k : Nat) : List Nat → Program k
  | [] => .done
  | n::ns => .frame n (price k n) (write _) (payment k n) (fun _ => install k ns)

theorem pay (w : Events k n) :
    mass (payment k n (write _ w)) = k*n ∧
    plus (cost w) (payment k n (write _ w)) = spread (k+1) n := by
  have ok := (cost_iff k n _).mp (Nat.le_refl _)
  rw [payment,roundtrip ok]
  have le : Le (cost w) (spread (k+1) n) :=
    fun i => Nat.le_trans (Sums.item (cost w) (Counting.all_fin i)) (Nat.le_of_eq (length w))
  have eq := consume le
  have sum : mass (spread (k+1) n) = k*n+n := by
    change Load.total (List.finRange (k+1)) (fun _ => n) = _
    rw [Sums.constant,List.length_finRange,Nat.succ_mul]
  rw [length,sum] at eq
  exact ⟨by omega,funext (fun i => Nat.add_sub_of_le (le i))⟩

theorem works {ns : List Nat} (ok : Schedule limit jobs ns)
    (budget : total k ns ≤ bits) (x : Cost (k+1)) : Handles (install k ns) limit jobs bits x := by
  induction ns generalizing jobs bits x with
  | nil => exact ok.1.symm
  | cons n ns ih =>
    have ⟨pos,le⟩ := ok.2 _ List.mem_cons_self
    have sum := ok.1
    rw [List.sum_cons] at sum
    change price k n + total k ns ≤ bits at budget
    refine ⟨pos,le,by omega,by omega,?_⟩
    intro w
    obtain ⟨a,h⟩ := pay w
    refine ⟨a,?_,ih ⟨by omega,fun i hi => ok.2 i (List.mem_cons_of_mem _ hi)⟩ (by omega) _⟩
    rw [h]
    exact refill _ _

theorem comparison {x : Cost (k+1)} (ok : Possible k limit jobs bits x) :
    ∃ ns, Schedule limit jobs ns ∧ total k ns ≤ bits + mass x * (limit+k) := by
  obtain ⟨p,h⟩ := ok
  exact extract (p := p) (x := x) ⟨⟨x,h⟩,fun _ => ⟨x,Nat.le_refl _,h⟩⟩

theorem exact (k limit jobs bits : Nat) :
    Possible k limit jobs bits (zero _) ↔ ∃ ns, Schedule limit jobs ns ∧ total k ns ≤ bits := by
  constructor
  · intro h
    simpa [empty] using comparison h
  · rintro ⟨ns,ok,small⟩
    exact ⟨_,works ok small _⟩

def Rate (k limit a d : Nat) :=
  ∀ n, 0 < n → n ≤ limit → a*n ≤ d*price k n

theorem bound {a d : Nat} (rate : Rate k limit a d) {ns : List Nat}
    (ok : Schedule limit jobs ns) : a*jobs ≤ d*total k ns := by
  induction ns generalizing jobs with
  | nil => rw [← ok.1,List.sum_nil,Nat.mul_zero]; exact Nat.zero_le _
  | cons n ns ih =>
    have ⟨pos,le⟩ := ok.2 _ List.mem_cons_self
    have tail := ih (jobs := ns.sum) ⟨rfl,fun i hi => ok.2 i (List.mem_cons_of_mem _ hi)⟩
    rw [← ok.1,List.sum_cons,Nat.mul_add]
    change _ ≤ d * (price k n + total k ns)
    rw [Nat.mul_add d]
    exact Nat.add_le_add (rate _ pos le) tail

theorem amortized {a d : Nat} (rate : Rate k limit a d) {x : Cost (k+1)}
    (ok : Possible k limit jobs bits x) :
    a*jobs ≤ d*(bits + mass x * (limit+k)) := by
  obtain ⟨_,layout,le⟩ := comparison ok
  exact Nat.le_trans (bound rate layout) (Nat.mul_le_mul_left _ le)

theorem repeated (k m : Nat) (pos : 0 < n) (le : n ≤ limit) (x : Cost (k+1)) :
    Possible k limit (m*n) (m*price k n) x := by
  have ok : Schedule limit (m*n) (List.replicate m n) := by
    refine ⟨List.sum_replicate_nat,?_⟩
    intro i h
    have := (List.mem_replicate.mp h).2
    subst i
    exact ⟨pos,le⟩
  have cost : total k (List.replicate m n) = m*price k n := by
    simp [total,Load.total,List.map_replicate]
  exact ⟨_,works ok (Nat.le_of_eq cost) x⟩

theorem optimal_cycles (m : Nat) (pos : 0 < n) (le : n ≤ limit)
    (rate : Rate k limit (price k n) n) (bits : Nat) :
    Possible k limit (m*n) bits (zero _) ↔ m*price k n ≤ bits := by
  constructor
  · intro h
    have goal := amortized rate h
    rw [empty,Nat.zero_mul,Nat.add_zero] at goal
    apply Nat.le_of_mul_le_mul_left _ pos
    rwa [show n*(m*price k n) = price k n*(m*n) by ac_rfl]
  · intro room
    obtain ⟨xs,layout,paid⟩ := (exact _ _ _ _).mp (repeated k m pos le _)
    exact (exact _ _ _ _).mpr ⟨_,layout,Nat.le_trans paid room⟩

end Delegation.Frames
