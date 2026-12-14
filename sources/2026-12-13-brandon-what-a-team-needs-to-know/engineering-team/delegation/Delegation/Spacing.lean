import Delegation.Migration

/-!
Where to place a bounded number of monitored cutoffs to minimize the
worst residual migration cost. The constant thresholds 0 and n+1
serve as free boundary markers.
-/
namespace Delegation.Gap
open Thresholds
variable {n k m r h : Nat} {ks : List Nat}

def longest : Nat → List Nat → Nat
  | n, [] => n
  | n, k::ks => max (n-k) (longest (k-1) ks)

theorem resize (ok : ordered n ks = true) (le : peak ks ≤ m) : ordered m ks = true := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨a,_,c⟩ := ordered_cons.mp ok
    change k ≤ m at le
    exact ordered_cons.mpr ⟨a,le,ih c (by omega)⟩

theorem split {r : Nat} (ok : ordered n (k::ks) = true) :
    Hole n (listKeys (k::ks)) r ↔ r ≤ n-k ∨ Hole (k-1) (listKeys ks) r := by
  obtain ⟨lt,le,sorted⟩ := ordered_cons.mp ok
  have prev := top sorted
  constructor
  · rintro ⟨p,bound,off⟩
    by_cases afterCut : k ≤ p
    · exact .inl (by omega)
    have gap : p+r < k := by
      by_cases span : k ≤ p+r
      · have bad := off k (by omega) span
        simp [listKeys,Join,only] at bad
      omega
    refine .inr ⟨p,by omega,?_⟩
    intro i lo hi
    have missed := off i lo hi
    simpa [listKeys,Join,only,show i ≠ k by omega] using missed
  · rintro (short|⟨p,bound,off⟩)
    · refine ⟨k,by omega,?_⟩
      intro i hi _
      simp [listKeys,Join,only,prev.2 i (by omega),show i ≠ k by omega]
    · refine ⟨p,by omega,?_⟩
      intro i lo hi
      simp [listKeys,Join,only,off _ lo hi,show i ≠ k by omega]

theorem missing (ok : ordered n ks = true) (r : Nat) :
    Hole n (listKeys ks) r ↔ r ≤ longest n ks := by
  induction ks generalizing n with
  | nil => exact ⟨length_bound,fun le => ⟨0,by simpa [longest] using le,fun _ _ _ => rfl⟩⟩
  | cons k ks ih =>
    have ⟨lt,_,s⟩ := ordered_cons.mp ok
    rw [split ok,ih (resize s (by omega : peak ks ≤ k-1)),longest]
    omega

theorem maximum (ok : ordered n ks = true) : Largest n (listKeys ks) (longest n ks) := by
  rw [Largest,missing ok,missing ok]
  omega

theorem coverage (ok : ordered n ks = true) (small : longest n ks ≤ h) :
    n ≤ (ks.length+1)*h + ks.length := by
  induction ks generalizing n with
  | nil => simpa [longest] using small
  | cons k ks ih =>
    obtain ⟨lt,_,rest⟩ := ordered_cons.mp ok
    rw [longest] at small
    have sub := ih (resize rest (by omega : peak ks ≤ k-1)) (by omega)
    rw [List.length_cons,Nat.succ_mul (ks.length+1)]
    omega

theorem bound (ok : ordered n ks = true) (cap : ks.length ≤ m) :
    n/(m+1) ≤ longest n ks := by
  have h := coverage ok (Nat.le_refl _)
  have more := Nat.mul_le_mul_right (longest n ks) (Nat.succ_le_succ cap)
  change (ks.length+1) * longest n ks ≤ (m+1) * longest n ks at more
  have goal : n < (m+1)*(longest n ks + 1) := by rw [Nat.mul_succ]; omega
  have := Nat.div_lt_of_lt_mul goal
  omega

def place (h : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | m+1,n => if h < n then (n-h) :: place h m (n-h-1) else []

theorem placing (h m n : Nat) (fits : n ≤ (m+1)*h + m) :
    ordered n (place h m n) = true ∧ (place h m n).length ≤ m ∧
    longest n (place h m n) ≤ h ∧ peak (place h m n) ≤ n := by
  induction m generalizing n with
  | zero =>
    simp [place,ordered,longest,peak]
    omega
  | succ m ih =>
    rw [place]
    split
    · rename_i enough
      rw [Nat.succ_mul (m+1)] at fits
      obtain ⟨ord,size,wide,topBound⟩ := ih (n-h-1) (by omega)
      rw [ordered_cons,List.length_cons,longest]
      exact ⟨⟨by omega,by omega,resize ord (by omega)⟩,by omega,by omega,show n-h ≤ n by omega⟩
    · simp [ordered,longest,peak]; omega

def spread (n m : Nat) := place (n/(m+1)) m n

theorem optimal (n m : Nat) :
    ordered n (spread n m) = true ∧ (spread n m).length ≤ m ∧
    longest n (spread n m) = n/(m+1) := by
  have eq := Nat.div_add_mod n (m+1)
  have rem := Nat.mod_lt n (Nat.zero_lt_succ m)
  change n % (m+1) < m+1 at rem
  obtain ⟨ok,len,hi,_⟩ := placing (n/(m+1)) m n (by omega)
  exact ⟨ok,len,Nat.le_antisymm hi (bound ok len)⟩

/-- Joint optimization over threshold placement, supplemental reads
and the wait until the team can support arbitrary new policies. -/
theorem design (n m b t : Nat) :
    (∃ keys, ordered n keys = true ∧ keys.length ≤ m ∧ Transfers n (listKeys keys) b t) ↔
    n/(m+1) ≤ b+t := by
  constructor
  · rintro ⟨keys,ok,le,transfer⟩
    exact Nat.le_trans (bound ok le) ((time_storage (maximum ok) _ _).mp transfer)
  · intro le
    obtain ⟨ok,len,eq⟩ := optimal n m
    exact ⟨_,ok,len,(time_storage (maximum ok) _ _).mpr (eq.symm ▸ le)⟩

end Delegation.Gap
