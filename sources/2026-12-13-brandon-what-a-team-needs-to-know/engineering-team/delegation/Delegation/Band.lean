import Delegation.Rolling

/-!
For a rolling threshold k one canonical window lies in the two
adjacent weight layers k and k-1. Scan from newest to oldest until
k positives or n+1-k negatives are seen, then fill older positions
with the opposite value.
-/
namespace Delegation.Rolling
open Bits

def fill : (n : Nat) → Bool → Bits n
  | 0,_ => ()
  | n+1,b => (b,fill n b)

def Band (n k : Nat) (x : Bits n) := weight n x = k ∨ weight n x + 1 = k

theorem bound (n : Nat) (x : Bits n) : weight n x ≤ n := by
  simpa [now] using limit n x 0

theorem empty (n : Nat) : weight n (fill n false) = 0 := by
  induction n <;> simp [fill,weight, *]

theorem saturated (n : Nat) : weight n (fill n true) = n := by
  induction n <;> simp [fill,weight, *]

theorem is_empty {n : Nat} {x : Bits n} (z : weight n x = 0) : x = fill n false := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨b,x⟩ := x
    cases b
    · exact Prod.ext rfl (ih z)
    · simp [weight] at z

theorem is_full {n : Nat} {x : Bits n} (z : weight n x = n) : x = fill n true := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨b,x⟩ := x
    cases b
    · change weight n x = n + 1 at z
      have := bound n x
      omega
    · exact Prod.ext rfl (ih (Nat.succ.inj z))

theorem silent {n k : Nat} (unreachable : n < k) (x y : Bits n) : Same n k x y := by
  intro t ht u hu
  have := limit n x t
  have := limit n y t
  omega

theorem head_equal {n k : Nat} {b c : Bool} {x y : Bits n} (low : 0 < k) (hi : k ≤ n+1)
    (eq : Same (n+1) k (b,x) (c,y)) : b = c := by
  have h := eq n (by omega) (k-1) (by omega)
  rw [retained,retained,expired _ (Nat.le_refl n),expired y (Nat.le_refl n)] at h
  cases b <;> cases c <;> simp [digit] at h ⊢ <;> omega

theorem same_head {n k : Nat} {b : Bool} {x y : Bits n} :
    Same (n+1) k (b,x) (b,y) ↔ Same n (k-digit b) x y := by
  constructor
  · intro same t ht u hu
    have eq := same t (by omega) u hu
    rw [retained,retained,if_pos ht,if_pos ht] at eq
    omega
  · intro same t ht u hu
    by_cases fits : t ≤ n
    · have eq := same t fits u hu
      rw [retained,retained,if_pos fits,if_pos fits]
      omega
    · rw [retained,retained,if_neg fits,if_neg fits]

theorem band_head {n k : Nat} {b : Bool} {x : Bits n} (low : 0 < k) :
    Band (n+1) k (b,x) ↔ Band n (k-digit b) x := by
  cases b <;> simp [Band,digit,weight] <;> omega

def compress : (n : Nat) → Nat → Bits n → Bits n
  | 0,_,_ => ()
  | n+1,k,(b,x) =>
    if k = 0 then fill (n+1) false
    else if n+1 < k then fill (n+1) true
    else (b,compress n (k - digit b) x)

theorem compress_spec (n k : Nat) (x : Bits n) (hi : k ≤ n+1) :
    Band n k (compress n k x) ∧ Same n k (compress n k x) x := by
  induction n generalizing k with
  | zero =>
    refine ⟨?_,?_⟩
    · simp [Band,weight]; omega
    · intro t ht u hu; simp [retained]
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨b,x⟩ := x
    rw [compress]
    split
    · rename_i h
      exact ⟨.inl ((empty _).trans h.symm),fun _ _ _ _ => by simp [h]⟩
    · rename_i pos
      split
      · rename_i large
        exact ⟨.inr (by rw [saturated]; omega),silent large _ _⟩
      · rename_i size
        obtain ⟨band,eq⟩ := ih (k-digit b) x (by omega)
        exact ⟨(band_head (by omega : 0 < k)).mpr band,same_head.mpr eq⟩

theorem unique {n k : Nat} {x y : Bits n} (bx : Band n k x) (by' : Band n k y)
    (eq : Same n k x y) : x = y := by
  induction n generalizing k with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    by_cases low : 0 < k
    · by_cases hi : k ≤ n+1
      · change Bool × Bits n at x y
        obtain ⟨b,x⟩ := x
        obtain ⟨c,y⟩ := y
        have head := head_equal low hi eq
        subst c
        exact Prod.ext rfl (ih ((band_head low).mp bx) ((band_head low).mp by')
          (same_head.mp eq))
      have := bound _ x
      have := bound _ y
      unfold Band at bx by'
      exact (is_full (x := x) (by omega)).trans (is_full (x := y) (by omega)).symm
    unfold Band at bx by'
    exact (is_empty (x := x) (by omega)).trans (is_empty (x := y) (by omega)).symm

theorem complete_invariant {n k : Nat} {x y : Bits n} (hi : k ≤ n+1) :
    Same n k x y ↔ compress n k x = compress n k y := by
  obtain ⟨bx,ex⟩ := compress_spec n k x hi
  obtain ⟨by',ey⟩ := compress_spec n k y hi
  constructor
  · intro same
    exact unique bx by' (fun t ht u hu =>
      (ex t ht u hu).trans ((same t ht u hu).trans (ey t ht u hu).symm))
  · intro e
    rw [e] at ex
    exact fun t ht u hu => (ex t ht u hu).symm.trans (ey t ht u hu)

end Delegation.Rolling
