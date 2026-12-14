import Delegation.Alert

/-!
What changes if an external source supplies the bit leaving the
window? Here lists are oldest first. Only streams with correct outgoing
bits constrain the observer. Inconsistent streams are unconstrained.
-/
namespace Delegation.Eviction
open Memory

abbrev Window := List Bool
abbrev Event := Bool × Bool

inductive Run : Window → List Event → Window → Prop
  | stay (w : Window) : Run w [] w
  | step (out fresh : Bool) (xs : Window) (events : List Event) (ys : Window)
      (rest : Run (xs ++ [fresh]) events ys) : Run (out::xs) ((out,fresh)::events) ys

variable {n k : Nat} {M : Type}

def answer (k : Nat) (w : Window) := decide (k ≤ w.count true)

def Accurate (n k : Nat) (write : Window → M) (run : Machine M Event Bool) :=
  ∀ w, w.length = n → ∀ events ys, Run w events ys →
    response run (write w) events = answer k ys

def start (m : Nat) (xs : Window) : Fin (m+1) :=
  ⟨xs.count true % (m+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

def count (m k : Nat) : Machine (Fin (m+1)) Event Bool where
  advance i pair :=
    ⟨(i.val - Rolling.digit pair.1 + Rolling.digit pair.2) % (m+1),
      Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  report i := decide (k ≤ i.val)

theorem started {w : Window} (size : w.length ≤ n) : (start n w).val = w.count true := by
  have bound := List.count_le_length (a := true) (l := w)
  exact Nat.mod_eq_of_lt (by omega)

theorem update {old fresh : Bool} {xs : Window} (room : (old::xs).length ≤ n) :
    (count n k).advance (start n (old::xs)) (old,fresh) = start n (xs++[fresh]) := by
  apply Fin.ext
  change ((start n (old::xs)).val - Rolling.digit old + Rolling.digit fresh) % (n+1) =
    (xs++[fresh]).count true % (n+1)
  rw [started room,List.count_append,List.count_cons]
  cases old <;> cases fresh <;> simp [Rolling.digit]

theorem enough (n k : Nat) : Accurate n k (start n) (count n k) := by
  intro w size events ys valid
  induction valid with
  | stay w =>
    change decide (k ≤ (start n w).val) = _
    rw [started (Nat.le_of_eq size)]
    rfl
  | step out fresh xs events ys rest ih =>
    change response (count n k) ((count n k).advance (start n (out::xs)) (out,fresh)) events = _
    rw [update (Nat.le_of_eq size)]
    exact ih (by simpa using size)

theorem identical {write : Window → M} {run : Machine M Event Bool}
    (ok : Accurate n k write run) {x y u v : Window} (lx : x.length = n) (ly : y.length = n)
    (eq : write x = write y) {events : List Event}
    (left : Run x events u) (right : Run y events v) : answer k u = answer k v := by
  rw [← ok _ lx events _ left,← ok _ ly events _ right,eq]

theorem copies (i j : Nat) (b : Bool) :
    List.replicate (i+j) b = List.replicate i b ++ List.replicate j b := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc,List.replicate_succ',ih,List.replicate_succ' (n := j),
      List.append_assoc]

theorem repeated (t : Nat) (old fresh : Bool) (xs : Window) :
    Run (List.replicate t old ++ xs) (List.replicate t (old,fresh))
      (xs ++ List.replicate t fresh) := by
  induction t generalizing xs with
  | zero => simpa using Run.stay xs
  | succ t ih =>
    rw [List.replicate_succ,List.replicate_succ,List.replicate_succ,List.cons_append]
    apply Run.step
    simpa [List.append_assoc] using ih (xs++[fresh])

/-- Below threshold choose the oldest bits to be negative. Otherwise
choose the oldest bits to be positive. This gives a common legal future
for every pair on the same side. -/
def witness (n k i : Nat) :=
  let yes := List.replicate i true
  let no := List.replicate (n-i) false
  if i < k then no ++ yes else yes ++ no

theorem witness_facts (k : Nat) {i : Nat} (le : i ≤ n) :
    (witness n k i).length = n ∧ (witness n k i).count true = i := by
  unfold witness
  split <;> simp [List.count_append,List.count_replicate] <;> omega

theorem add_ones {i t : Nat} (low : i < k) (many : t ≤ n-i) :
    ∃ w, Run (witness n k i) (List.replicate t (false,true)) w ∧ w.count true = i+t := by
  have eq : n-i = t + (n-i-t) := by omega
  have rep := repeated t false true (List.replicate (n-i-t) false ++ List.replicate i true)
  exact ⟨_,by simp only [witness,if_pos low]; rw [eq,copies,List.append_assoc]; exact rep,
    by simp [List.count_append,List.count_replicate]⟩

theorem remove_ones {i t : Nat} (high : k ≤ i) (many : t ≤ i) :
    ∃ w, Run (witness n k i) (List.replicate t (true,false)) w ∧ w.count true = i-t := by
  have eq : List.replicate i true = List.replicate t true ++ List.replicate (i-t) true :=
    (congrArg (fun u => List.replicate u true) (show i = t+(i-t) by omega)).trans (copies _ _ _)
  have rep := repeated t true false (List.replicate (i-t) true ++ List.replicate (n-i) false)
  exact ⟨_,by simp only [witness,if_neg (Nat.not_lt.mpr high)]; rw [eq,List.append_assoc]; exact rep,
    by simp [List.count_append,List.count_replicate]⟩

theorem separate {write : Window → M} {run : Machine M Event Bool}
    (ok : Accurate n k write run) (pos : 0 < k) (le : k ≤ n)
    {i j : Nat} (lt : i < j) (bound : j ≤ n) :
    write (witness n k i) ≠ write (witness n k j) := by
  intro same
  obtain ⟨li,ci⟩ := witness_facts k (show i ≤ n by omega)
  obtain ⟨lj,cj⟩ := witness_facts k bound
  by_cases small : j < k
  · obtain ⟨u,ru,cu⟩ := add_ones (n := n) (t := k-j) (show i < k by omega) (by omega)
    obtain ⟨v,rv,cv⟩ := add_ones (n := n) (t := k-j) small (by omega)
    have eq := identical ok li lj same ru rv
    simp [answer] at eq
    omega
  by_cases large : k ≤ i
  · obtain ⟨u,ru,cu⟩ := remove_ones (n := n) (t := i+1-k) large (by omega)
    obtain ⟨v,rv,cv⟩ := remove_ones (n := n) (t := i+1-k) (show k ≤ j by omega) (by omega)
    have eq := identical ok li lj same ru rv
    simp [answer] at eq
    omega
  have eq := identical ok li lj same (.stay _) (.stay _)
  simp [answer] at eq
  omega

end Delegation.Eviction
