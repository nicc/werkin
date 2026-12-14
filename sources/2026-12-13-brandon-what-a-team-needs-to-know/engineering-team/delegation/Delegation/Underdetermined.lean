import Delegation.Block

/-!
The work, permissions, cases and answer function alone need not identify
even an approximately optimal team. Here only the relative price of
human direction varies between two environments.
-/
namespace Delegation.Index
open Distributed

def exponent (k : Nat) := (k+1)+(k+1)+1

theorem large_enough (k : Nat) : k * (exponent k + 1) < 2^(exponent k) := by
  unfold exponent
  rw [Nat.pow_succ,Nat.pow_add]
  have lower := Nat.mul_le_mul (two_linear (k+1)) (two_linear (k+1))
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at lower ⊢
  omega

/-- Two attention prices defeat any fixed deterministic communication
policy by an arbitrarily large factor. The cheap policy is exhibited
on the very same instance. No changes to the required output or sensors. -/
theorem price_ignorance (k : Nat) :
    let n := 2^(exponent k)
    ∀ p : Exchange n, Accurate n p →
      ∃ h z, (h = 1 ∨ h = k*n+1) ∧ Budget n h 1 z ∧
        ∃ x, k*z < tariff n p h 1 x := by
  intro n p ok
  have pos : 0 < n := Nat.two_pow_pos _
  obtain ⟨x,hard⟩ := bottleneck pos ok
  let b := volume (work n) x false p
  let c := volume (work n) x true p
  change n ≤ 2^b*c at hard
  by_cases silent : b = 0
  · rw [silent,Nat.pow_zero,Nat.one_mul] at hard
    refine ⟨1,exponent k+1,Or.inl rfl,?_,x,?_⟩
    · rw [budget_iff pos]
      exact ⟨exponent k,1,by simp [Cost],by simp [n]⟩
    · have growth : k*(exponent k+1) < n := large_enough k
      change k*(exponent k+1) < 1*b+1*c
      omega
  · refine ⟨k*n+1,n,Or.inr rfl,?_,x,?_⟩
    · rw [budget_iff pos]
      exact ⟨0,n,by simp [Cost],by simp⟩
    · have lower := Nat.le_mul_of_pos_right (k*n+1) (by omega : 0 < b)
      change k*n < (k*n+1)*b+1*c
      omega

/-- A bounded error in the attention price admits a robust response.
If the true price is between the planning price and r times that price,
a plan optimal for the planning price is r-competitive. -/
theorem price_band {n h h' a r z : Nat} (atLeast : h ≤ h')
    (atMost : h' ≤ r*h) (pos : 0 < r) (opt : Optimal n h a z)
    {p : Exchange n} (ok : Accurate n p)
    (paid : ∀ x, tariff n p h a x ≤ z)
    {v : Nat} (alternative : Budget n h' a v) :
    Accurate n p ∧ ∀ x, tariff n p h' a x ≤ r*v := by
  obtain ⟨q,accurate,bound⟩ := alternative
  have low : z ≤ v := by
    apply opt.2
    refine ⟨q,accurate,?_⟩
    intro x
    apply Nat.le_trans _ (bound x)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ atLeast) (Nat.le_refl _)
  refine ⟨ok,?_⟩
  intro x
  apply Nat.le_trans _ (Nat.mul_le_mul_left r (Nat.le_trans (paid x) low))
  unfold tariff Cost
  rw [Nat.mul_add,← Nat.mul_assoc r h]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ atMost) (Nat.le_mul_of_pos_left _ pos)

def FitsPrice (n h a : Nat) (p : Exchange n) :=
  Accurate n p ∧ ∀ z, Budget n h a z → ∀ x, tariff n p h a x ≤ z

theorem query_optimal {b k h a : Nat} (optimal : Optimal (2^b * 2^k) h a (Cost h a b (2^k))) :
    FitsPrice (2^b * 2^k) h a (query (2^b * 2^k) b (2^k)) := by
  refine ⟨fun x => (query_reads (Nat.le_refl (2^b*2^k)) x).1,?_⟩
  intro z budget x
  unfold tariff
  rw [(query_volumes _ _ _ x).1,(query_volumes _ _ _ x).2]
  exact optimal.2 z budget

/-- One externally supplied bit of cost context selects an exact optimum
in each of the two environments witnessing unbounded loss. -/
theorem one_bit_of_context {k : Nat} (pos : 0 < k) :
    let n := 2^(exponent k)
    ∃ choose : Bool → Exchange n,
      FitsPrice n 1 1 (choose false) ∧ FitsPrice n (k*n+1) 1 (choose true) := by
  intro n
  let d := exponent k
  let cheap := query n d 1
  let dear := query n 0 n
  refine ⟨fun bit => if bit then dear else cheap,?_,?_⟩
  · have h := query_optimal ((block_iff d 0 1 1).mpr ⟨Or.inl rfl,Or.inr (by decide)⟩)
    rw [show 2^d * 2^0 = n by simp [n,d]] at h
    exact h
  · have le : 1*2^d ≤ 2*(k*n+1) := by
      have large := Nat.le_mul_of_pos_left n pos
      change 1*n ≤ 2*(k*n+1)
      omega
    have h := query_optimal ((block_iff 0 d (k*n+1) 1).mpr ⟨Or.inr le,Or.inl rfl⟩)
    rw [show 2^0 * 2^d = n by simp [n,d]] at h
    exact h

end Delegation.Index
