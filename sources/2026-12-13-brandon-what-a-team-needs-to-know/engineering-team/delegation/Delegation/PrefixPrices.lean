import Delegation.Expiry

/-! Count the possible records by partitioning on the newest flag.
This argument uses both a supply of pairwise distinct representatives
and a bound on every such supply. -/
namespace Delegation.Renewal
open First

variable {m n b r k l : Nat} {x y : Run} {R T U : Run → Run → Prop}

def Price (R : Run → Run → Prop) (k : Nat) :=
  Fits R k ∧ ∃ xs : List Run, xs.length = k ∧ xs.Pairwise (fun x y => ¬ R x y)

theorem priced (h : Price R k) : Fits R m ↔ k ≤ m := by
  constructor
  · intro g
    obtain ⟨xs,eq,ne⟩ := h.2
    rw [← eq]
    exact g _ ne
  · exact fun le xs ne => Nat.le_trans (h.1 _ ne) le

theorem transfer (eq : ∀ x y, R x y ↔ T x y) (h : Price T k) : Price R k := by
  obtain ⟨a,xs,len,ne⟩ := h
  exact ⟨cheaper (fun x y => (eq x y).mpr) a,xs,len,ne.imp
    (fun {x y} g ok => g ((eq x y).mp ok))⟩

def drop (x : Run) : Run := fun j => x (j+1)

theorem restore (x : Run) : push (drop x) (x 0) = x := by
  funext i; cases i <;> rfl

theorem join (zero : ∀ x y, R (push x false) (push y false) ↔ T x y)
    (one : ∀ x y, R (push x true) (push y true) ↔ U x y)
    (cross : ∀ x y, ¬R (push x false) (push y true)) (a : Price T k) (b : Price U l) :
    Price R (k+l) := by
  constructor
  · intro xs ne
    have part (d : Bool) (A : Run → Run → Prop) (c : Nat) (limit : Fits A c)
        (eq : ∀ x y, R (push x d) (push y d) ↔ A x y)
        (f : Run → Bool) (flag : ∀ x, f x = true → x 0 = d) :
        (xs.filter f).length ≤ c := by
      rw [← List.length_map (f := drop)]
      apply limit
      apply List.pairwise_map.mpr
      apply (List.Pairwise.filter f ne).imp_of_mem
      intro x y mx my neq same
      have h := (eq _ _).mpr same
      have ex := flag x (List.mem_filter.mp mx).2
      have ey := flag y (List.mem_filter.mp my).2
      have rx := restore x
      have ry := restore y
      rw [ex] at rx
      rw [ey] at ry
      rw [rx,ry] at h
      exact neq h
    rw [← Counting.split_length (fun x : Run => x 0) xs]
    exact Nat.add_le_add (part false _ _ a.1 zero _ (by simp))
      (part true _ _ b.1 one _ (by simp))
  · obtain ⟨ys,len,dy⟩ := a.2
    obtain ⟨zs,wid,dz⟩ := b.2
    refine ⟨ys.map (fun y => push y false) ++ zs.map (fun z => push z true),
      by simp [len,wid],?_⟩
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (dy.imp (fun {x y} h e => h ((zero x y).mp e))),
      List.pairwise_map.mpr (dz.imp (fun {x y} h e => h ((one x y).mp e))),?_⟩
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact cross a b

theorem equal_bit (z : Bool) :
    Before (b+1) (push x z) (push y z) ↔ Before b x y :=
  ⟨fun eq j l => eq (j+1) (by omega),fun eq => sees eq z⟩

theorem raw (b : Nat) : Price (Before b) (2^b) := by
  induction b with
  | zero =>
    refine ⟨fun xs ne => Counting.same_label true (ne.imp (fun h _ => h (fun _ l => by omega))),
      [ok],rfl,by simp⟩
  | succ b ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact join (fun _ _ => equal_bit _) (fun _ _ => equal_bit _)
      (fun _ _ h => Bool.false_ne_true (h 0 (by omega))) ih ih

end Delegation.Renewal
