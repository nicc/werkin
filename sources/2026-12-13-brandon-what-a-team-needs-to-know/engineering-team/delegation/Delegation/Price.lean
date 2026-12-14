import Delegation.Replication

/-!
Exact replication frontier and a separation from all separable
integer prices, including signed prices and arbitrary positive units.
-/
namespace Delegation.Replication

def six : List Call :=
  [(0,0,0),(1,1,7),(2,2,8),(3,3,3),(4,4,1),(6,6,3)]

def twelve : List Call :=
  [(0,1,8),(1,0,8),(2,4,3),(3,6,0),(4,2,3),(6,3,0),
   (0,2,7),(1,1,7),(2,6,1),(3,3,3),(4,4,1),(6,0,3)]

theorem single : Has 1 six ∧ six.countP late = 5 := by decide
theorem duplicated : Has 2 twelve ∧ twelve.countP late = 12 := by decide

def witness : Nat → List Call
  | 0 => []
  | 1 => six
  | n+2 => witness n ++ twelve

theorem witness_opt (n : Nat) :
    Has n (witness n) ∧ (witness n).countP late = n*6 - n%2 := by
  match n with
  | 0 => decide
  | 1 => exact single
  | n+2 =>
    obtain ⟨bag,obtainable⟩ := witness_opt n
    rw [witness,List.countP_append,obtainable,duplicated.2]
    exact ⟨add bag duplicated.1,by rw [Nat.add_mod_right]; have := Nat.mod_le n 2; omega⟩

theorem sharp {n : Nat} {ts : List Call} (h : Has n ts) :
    ts.countP late ≤ n*6 - n%2 := by
  have size := length h
  have le : ts.countP late ≤ ts.length := List.countP_le_length
  by_cases full : ts.countP late = ts.length
  · have := even_required h full
    omega
  · omega

theorem parity_frontier (n : Nat) :
    (∃ ts, Has n ts ∧ ts.countP late = ts.length) ↔ n%2 = 0 := by
  constructor
  · rintro ⟨ts,h,all⟩
    have := even_required h all
    omega
  · intro even
    have best := witness_opt n
    exact ⟨_,best.1,by rw [best.2,even,Nat.sub_zero,length best.1]⟩

/-- A local price may be an arbitrary signed function of the duration.
The unit may be scaled to clear any common rational denominator. -/
structure Prices where
  left : Nat → Int
  middle : Nat → Int
  right : Nat → Int

def receipt (p : Prices) (t : Call) := p.left (a t) + p.middle (b t) + p.right (c t)
def revenue (p : Prices) := (first.map p.left).sum + (first.map p.middle).sum + (last.map p.right).sum

def Covers (p : Prices) (unitCost : Int) :=
  ∀ t, a t ∈ first → b t ∈ first → c t ∈ last →
    (if late t then unitCost else 0) ≤ receipt p t

theorem sum_price {xs ys : List Int} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem credit_price (xs : List Nat) (n : Nat) (f : Nat → Int) :
    ((copies xs n).map f).sum = (n : Int) * (xs.map f).sum := by
  have append (us vs : List Int) : (us++vs).sum = us.sum + vs.sum := by
    induction us with
    | nil => simp
    | cons u us ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Int.add_assoc]
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,List.map_append,append,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem ledger (p : Prices) {n : Nat} {ts : List Call} (h : Has n ts) :
    (ts.map (receipt p)).sum = (n : Int) * revenue p := by
  have split (us : List Call) : (us.map (receipt p)).sum =
      ((us.map a).map p.left).sum + ((us.map b).map p.middle).sum +
      ((us.map c).map p.right).sum := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons,List.sum_cons,receipt,ih]
      omega
  rw [split,sum_price (h.1.map p.left),sum_price (h.2.1.map p.middle),
    sum_price (h.2.2.map p.right),credit_price,credit_price,credit_price]
  unfold revenue
  rw [Int.mul_add,Int.mul_add]

theorem collected {p : Prices} {unitCost : Int} (covers : Covers p unitCost)
    {n : Nat} {ts : List Call} (h : Has n ts) :
    (ts.countP late : Int)*unitCost ≤ (n : Int)*revenue p := by
  have fact (us : List Call) (support : ∀ t, t ∈ us → t ∈ ts) :
      (us.countP late : Int)*unitCost ≤ (us.map (receipt p)).sum := by
    induction us with
    | nil => simp
    | cons t us ih =>
      have mem := support _ List.mem_cons_self
      have charge := covers t
        (copies_mem (h.1.mem_iff.mp (List.mem_map.mpr ⟨t,mem,rfl⟩)))
        (copies_mem (h.2.1.mem_iff.mp (List.mem_map.mpr ⟨t,mem,rfl⟩)))
        (copies_mem (h.2.2.mem_iff.mp (List.mem_map.mpr ⟨t,mem,rfl⟩)))
      have rest := ih (fun x hx => support _ (List.mem_cons_of_mem _ hx))
      rw [List.countP_cons,List.map_cons,List.sum_cons]
      cases test : late t <;> simp [test,Int.add_mul] at charge ⊢ <;> omega
  rw [← ledger p h]
  exact fact ts (fun _ m => m)

/-- Any additive local certificate prices one copy as if all six
requests could fail. The actual sharp upper bound for one copy is five. -/
theorem no_price {p : Prices} {unitCost : Int} (covers : Covers p unitCost) :
    6*unitCost ≤ revenue p := by
  have high := collected covers duplicated.1
  rw [duplicated.2] at high
  omega

theorem gap :
    (∀ ts, Has 1 ts → ts.countP late ≤ 5) ∧
    (∃ ts, Has 1 ts ∧ ts.countP late = 5) ∧
    (∃ ts, Has 2 ts ∧ ts.countP late = 12) ∧
    ¬ ∃ (p : Prices) (q : Int), 0 < q ∧ Covers p q ∧ revenue p < 6*q := by
  refine ⟨fun _ h => sharp h,⟨_,single⟩,⟨_,duplicated⟩,?_⟩
  rintro ⟨p,q,_,covers,strict⟩
  have := no_price covers; omega

end Delegation.Replication
