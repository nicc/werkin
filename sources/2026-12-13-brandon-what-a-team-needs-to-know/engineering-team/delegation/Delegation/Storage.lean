import Delegation.PolicySpace
import Delegation.Queue

namespace Delegation
def digits (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

theorem digits_iff (n b : Nat) : digits n ≤ b ↔ n ≤ 2^b := by
  unfold digits
  by_cases tiny : n ≤ 1
  · rw [if_pos tiny]
    have := Nat.two_pow_pos b
    omega
  · rw [if_neg tiny]
    have := Nat.log2_lt (k := b) (n := n-1) (by omega)
    omega

namespace Eviction
open Memory
variable {M : Type} {n k b : Nat} {K : Thresholds.Keys}

def Restrict (p : Machine M Event (Nat → Bool)) (k : Nat) : Machine M Event Bool :=
  ⟨p.advance,fun m => p.report m k⟩

def Shares (n : Nat) (K : Thresholds.Keys) (b : Nat) :=
  ∃ (write : Window → Bits b) (run : Machine (Bits b) Event (Nat → Bool)),
  ∀ k, K k = true → Accurate n k write (Restrict run k)

def counted (n b : Nat) : Machine (Bits b) Event (Nat → Bool) :=
  let f := fun i : Fin (n+1) => Bits.code b i.val
  let g := fun x : Bits b => Fin.mk (Bits.value b x % (n+1)) (Nat.mod_lt _ (Nat.zero_lt_succ _))
  ⟨(via (count n 0) f g).advance,fun x k => (via (count n k) f g).report x⟩

theorem shares (real : Thresholds.active n K = true) :
    Shares n K b ↔ digits (n+1) ≤ b := by
  rw [digits_iff]
  constructor
  · rintro ⟨write,run,good⟩
    obtain ⟨k,pos,le,hk⟩ := Thresholds.active_iff.mp real
    exact (bits pos le b).mp ⟨_,_,good k hk⟩
  · intro room
    let f := fun i : Fin (n+1) => Bits.code b i.val
    let g := fun x : Bits b => Fin.mk (Bits.value b x % (n+1)) (Nat.mod_lt _ (Nat.zero_lt_succ _))
    refine ⟨f ∘ start n,counted n b,?_⟩
    intro i _
    apply rename (k := i) f g
    intro j
    apply Fin.ext
    change Bits.value b (Bits.code b j.val) % (n+1) = j.val
    rw [Bits.value_code _ (Nat.lt_of_lt_of_le j.isLt room),Nat.mod_eq_of_lt j.isLt]

end Eviction

namespace Thresholds
theorem ordered_active {n k : Nat} {ks : List Nat} (sorted : ordered n (k::ks) = true) :
    active n (listKeys (k::ks)) = true := by
  have h := ordered_cons.mp sorted
  exact active_iff.mpr ⟨k,by omega,h.2.1,by simp [listKeys,Join,only]⟩

/-- Minimal independent allocations for three architectures. Source
bits concern an upstream delay line, charged separately from the monitor. -/
theorem three_prices {n k : Nat} {ks : List Nat} (sorted : ordered n (k::ks) = true) (b : Nat) :
    (Memory.Fits (watch n (listKeys (k::ks))) b ↔ digits (measure n (k::ks)) ≤ b) ∧
    (Eviction.Shares n (listKeys (k::ks)) b ↔ digits (n+1) ≤ b) ∧
    (Queue.Needs n b ↔ n ≤ b) :=
  ⟨(exact_measure sorted b).trans (digits_iff _ _).symm,
    Eviction.shares (ordered_active sorted),Queue.minimum _ _⟩

end Thresholds
end Delegation
