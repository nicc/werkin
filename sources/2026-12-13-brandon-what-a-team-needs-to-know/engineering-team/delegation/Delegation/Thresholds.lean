import Delegation.Alert

/-!
The allowed policies form a set of thresholds. The owner can change
the chosen threshold after any history. One maintained state must be
sufficient for whichever threshold is selected.
-/
namespace Delegation.Thresholds
open Memory Rolling

abbrev Keys := Nat → Bool
def active (n : Nat) (K : Keys) := (List.range n).any fun i => K (i+1)
def lower (K : Keys) : Keys := fun k => K (k+1)
def only (k : Nat) : Keys := fun i => decide (i = k)
def through (k : Nat) : Keys := fun i => decide (i ≤ k)

def SameFor (n : Nat) (K : Keys) (x y : Bits n) : Prop :=
  ∀ k, K k = true → Same n k x y

theorem active_iff {n : Nat} {K : Keys} :
    active n K = true ↔ ∃ k, 0 < k ∧ k ≤ n ∧ K k = true := by
  simp only [active,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i+1,by omega,hi,h⟩
  · rintro ⟨_|k,positive,le,h⟩
    · omega
    · exact ⟨k,le,h⟩

theorem irrelevant {n : Nat} {K : Keys} (off : active n K ≠ true) (x y : Bits n) :
    SameFor n K x y := by
  intro k hk
  by_cases zero : k = 0
  · exact fun _ _ _ _ => by simp [zero]
  apply silent
  exact Nat.lt_of_not_ge (fun le => off (active_iff.mpr ⟨k,by omega,le,hk⟩))

theorem head {n : Nat} {K : Keys} (on : active (n+1) K = true)
    {a b : Bool} {x y : Bits n} (eq : SameFor (n+1) K (a,x) (b,y)) : a = b := by
  obtain ⟨k,lo,hi,hk⟩ := active_iff.mp on
  exact head_equal lo hi (eq k hk)

theorem negative {n : Nat} {K : Keys} {x y : Bits n} :
    SameFor (n+1) K (false,x) (false,y) ↔ SameFor n K x y := by
  unfold SameFor
  simp [same_head,digit]

theorem positive {n : Nat} {K : Keys} {x y : Bits n} :
    SameFor (n+1) K (true,x) (true,y) ↔ SameFor n (lower K) x y := by
  constructor
  · exact fun h k hk => same_head.mp (h (k+1) hk)
  · intro h k hk
    cases k with
    | zero => exact fun _ _ _ _ => by simp
    | succ k => exact same_head.mpr (h k hk)

def watch (n : Nat) (K : Keys) : Machine (Bits n) Bool ({i // K i = true} → Bool) where
  advance := shift n
  report x i := (alarm n i.val).report x

theorem view (n : Nat) (K : Keys) (x : Bits n) (es : List Bool) (i : {k // K k = true}) :
    response (watch n K) x es i = response (alarm n i.val) x es := rfl

theorem equivalent {n : Nat} {K : Keys} {x y : Bits n} :
    Equivalent (watch n K) x y ↔ SameFor n K x y := by
  constructor
  · intro eq k hk
    apply observable
    funext es
    exact congrFun (congrFun eq es) ⟨k,hk⟩
  · intro same
    funext es i
    exact congrFun (indistinguishable (same i i.property)) es

def capacity : Nat → Keys → Nat
  | 0,_ => 1
  | n+1,K => if active (n+1) K then capacity n K + capacity n (lower K) else 1

def code : (n : Nat) → Keys → Bits n → Nat
  | 0,_,_ => 0
  | n+1,K,(b,x) =>
    if active (n+1) K then (if b then capacity n K + code n (lower K) x else code n K x)
    else 0

def word : (n : Nat) → Keys → Nat → Bits n
  | 0,_,_ => ()
  | n+1,K,i =>
    if !active (n+1) K then fill (n+1) false
    else if i < capacity n K then (false,word n K i)
    else (true,word n (lower K) (i - capacity n K))

theorem nonzero (n : Nat) (K : Keys) : 0 < capacity n K := by
  induction n generalizing K with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := ih K
    rw [capacity]
    split <;> omega

theorem in_range (n : Nat) (K : Keys) (x : Bits n) : code n K x < capacity n K := by
  induction n generalizing K with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨b,x⟩ := x
    have := ih K x
    have := ih (lower K) x
    rw [code,capacity]
    split <;> cases b <;> simp <;> omega

theorem all_labels (n : Nat) (K : Keys) {i : Nat} (lt : i < capacity n K) :
    code n K (word n K i) = i := by
  induction n generalizing K i with
  | zero => simp [capacity] at lt; exact lt.symm
  | succ n ih =>
    by_cases on : active (n+1) K = true
    · rw [capacity,if_pos on] at lt
      rw [word,if_neg (by simp [on])]
      split
      · rename_i low
        rw [code,if_pos on,if_neg (by decide),ih K low]
      · rw [code,if_pos on,if_pos rfl,ih (lower K) (by omega)]
        omega
    · simp [capacity,on] at lt
      rw [word,if_pos (by simp [on]),fill,code,if_neg on]
      exact lt.symm

theorem same_code {n : Nat} {K : Keys} {x y : Bits n} :
    code n K x = code n K y ↔ SameFor n K x y := by
  induction n generalizing K with
  | zero => exact ⟨fun _ _ _ _ _ _ _ => by simp [retained],fun _ => rfl⟩
  | succ n ih =>
    change Bool × Bits n at x y
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    by_cases on : active (n+1) K = true
    · by_cases same : a = b
      · subst b
        cases a
        · simp [code,on,negative,ih]
        · simp [code,on,positive,ih]
      have hx := in_range n K x
      have hy := in_range n K y
      refine ⟨?_,fun eq => (same (head on eq)).elim⟩
      cases a <;> cases b <;> simp [code,on] at same ⊢ <;> omega
    · exact ⟨fun _ => irrelevant on _ _,fun _ => by simp [code,on]⟩

end Delegation.Thresholds
