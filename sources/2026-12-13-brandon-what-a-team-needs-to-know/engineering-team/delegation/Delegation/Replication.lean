import Delegation.Conservation

/-!
Three complete duration histograms. How many calls can exceed eight
units? Replication changes which perfect matchings are possible.
-/
namespace Delegation.Replication

abbrev Call := Nat × Nat × Nat
def a (x : Call) := x.1
def b (x : Call) := x.2.1
def c (x : Call) := x.2.2
def elapsed (x : Call) := a x + b x + c x
def late (x : Call) := decide (8 < elapsed x)

def first : List Nat := [0,1,2,3,4,6]
def last : List Nat := [0,1,3,3,7,8]

def copies (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => xs ++ copies xs n

def Has (n : Nat) (ts : List Call) : Prop :=
  (ts.map a).Perm (copies first n) ∧ (ts.map b).Perm (copies first n) ∧
    (ts.map c).Perm (copies last n)

instance (n : Nat) (ts : List Call) : Decidable (Has n ts) := by unfold Has; infer_instance

theorem copies_add (xs : List Nat) (n m : Nat) :
    copies xs (n+m) = copies xs n ++ copies xs m := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

theorem copies_mem {xs : List Nat} {n v : Nat} (h : v ∈ copies xs n) : v ∈ xs := by
  induction n with
  | zero => simp [copies] at h
  | succ n ih =>
    rw [copies,List.mem_append] at h
    exact h.elim id ih

theorem copies_length (xs : List Nat) (n : Nat) : (copies xs n).length = n*xs.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_count (xs : List Nat) (n : Nat) (p : Nat → Bool) :
    (copies xs n).countP p = n*xs.countP p := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.countP_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_sum (xs : List Nat) (n : Nat) : (copies xs n).sum = n*xs.sum := by
  have append (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,append,ih,Nat.succ_mul,Nat.add_comm]

theorem add {n m : Nat} {xs ys : List Call} (hx : Has n xs) (hy : Has m ys) :
    Has (n+m) (xs++ys) := by
  simp only [Has,List.map_append,copies_add]
  exact ⟨hx.1.append hy.1,hx.2.1.append hy.2.1,hx.2.2.append hy.2.2⟩

theorem length {n : Nat} {ts : List Call} (h : Has n ts) : ts.length = n*6 := by
  have e := h.1.length_eq
  rw [List.length_map,copies_length] at e
  exact e

theorem sum_elapsed (ts : List Call) :
    (ts.map elapsed).sum = (ts.map a).sum + (ts.map b).sum + (ts.map c).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih,elapsed]
    omega

theorem total {n : Nat} {ts : List Call} (h : Has n ts) :
    (ts.map elapsed).sum = ts.length*9 := by
  rw [sum_elapsed,Window.Latency.sum_invariant h.1,Window.Latency.sum_invariant h.2.1,
    Window.Latency.sum_invariant h.2.2,copies_sum,copies_sum,length h]
  change n*16+n*16+n*22 = n*6*9
  omega

theorem rigid (ts : List Call) (slow : ∀ t, t ∈ ts → late t = true) :
    ts.length*9 ≤ (ts.map elapsed).sum ∧
    ((ts.map elapsed).sum = ts.length*9 → ∀ t, t ∈ ts → elapsed t = 9) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨lo,critical⟩ := ih (fun x hx => slow _ (List.mem_cons_of_mem _ hx))
    have high : 8 < elapsed t := of_decide_eq_true (slow _ List.mem_cons_self)
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro eq x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · omega
    · exact critical (by omega) _ mem

def ones (i : Nat) := decide (i = 1)
def eight (i : Nat) := decide (i = 8)
def double (t : Call) := ones (a t) && ones (b t)

/-- On a nine-unit call, an occurrence of 1 at the first or second
stage is either paired with zero and an 8, or paired with another 1. -/
theorem local_parity (t : Call) (ha : a t ∈ first) (hb : b t ∈ first) (hc : c t ∈ last)
    (tight : elapsed t = 9) :
    Window.bit (ones (a t)) + Window.bit (ones (b t)) =
      Window.bit (eight (c t)) + 2*Window.bit (double t) := by
  simp only [first,last,List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
  unfold elapsed at tight
  by_cases ax : a t = 1 <;> by_cases bx : b t = 1 <;> by_cases cx : c t = 8 <;>
    simp [Window.bit,ones,eight,double,ax,bx,cx] <;> omega

theorem combined (ts : List Call) (ha : ∀ t, t ∈ ts → a t ∈ first)
    (hb : ∀ t, t ∈ ts → b t ∈ first) (hc : ∀ t, t ∈ ts → c t ∈ last)
    (tight : ∀ t, t ∈ ts → elapsed t = 9) :
    (ts.map a).countP ones + (ts.map b).countP ones =
      (ts.map c).countP eight + 2*ts.countP double := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have rest := ih (fun x h => ha _ (List.mem_cons_of_mem _ h))
      (fun x h => hb _ (List.mem_cons_of_mem _ h)) (fun x h => hc _ (List.mem_cons_of_mem _ h))
      (fun x h => tight _ (List.mem_cons_of_mem _ h))
    have now := local_parity t (ha _ List.mem_cons_self) (hb _ List.mem_cons_self)
      (hc _ List.mem_cons_self) (tight _ List.mem_cons_self)
    unfold Window.bit at now
    simp only [List.map_cons,List.countP_cons]
    omega

/-- A divisibility certificate. A perfect alignment forces an even
number of copies, independent of how requests are paired. -/
theorem even_required {n : Nat} {ts : List Call} (h : Has n ts)
    (all : ts.countP late = ts.length) : n = 2*ts.countP double := by
  have tight := (rigid ts (List.countP_eq_length.mp all)).2 (total h)
  have eq := combined ts
    (fun t ht => copies_mem (h.1.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩)))
    (fun t ht => copies_mem (h.2.1.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩)))
    (fun t ht => copies_mem (h.2.2.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩))) tight
  have ca : (ts.map a).countP ones = n := by
    rw [h.1.countP_congr (p' := ones) (by intro _ _; rfl),copies_count]
    change n*1 = n; omega
  have cb : (ts.map b).countP ones = n := by
    rw [h.2.1.countP_congr (p' := ones) (by intro _ _; rfl),copies_count]
    change n*1 = n; omega
  have cc : (ts.map c).countP eight = n := by
    rw [h.2.2.countP_congr (p' := eight) (by intro _ _; rfl),copies_count]
    change n*1 = n; omega
  omega

end Delegation.Replication
