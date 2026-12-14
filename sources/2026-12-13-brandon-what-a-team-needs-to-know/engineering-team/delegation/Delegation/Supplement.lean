import Delegation.Fiber
import Delegation.Codebook

/-!
Exactly how many supplementary bits are required after every marginal
is available? The same encoder works for all the possible marginals.
The reporter has access to one joint statistic.
-/
namespace Delegation.Interaction
open Fingerprint

def CompleteReport {n k : Nat} (H : Nat) (send : Hist (n+1) → Bits k) :=
  ∀ f g, sum (n+1) f = H → Agree (n+1) f g → send f = send g → f = g

theorem mod_short {a b w : Nat} (near : ((a : Int) - b).natAbs < w)
    (eq : a%w = b%w) : a = b := by
  have splitA := Nat.div_add_mod a w
  have splitB := Nat.div_add_mod b w
  rw [eq] at splitA
  rcases Nat.lt_trichotomy (a/w) (b/w) with lt|same|gt
  · have step : w*(a/w + 1) ≤ w*(b/w) := Nat.mul_le_mul_left _ lt
    rw [Nat.mul_succ] at step
    omega
  · rw [same] at splitA; omega
  · have step : w*(b/w + 1) ≤ w*(a/w) := Nat.mul_le_mul_left _ gt
    rw [Nat.mul_succ] at step
    omega

def residual (n H k : Nat) (f : Hist (n+1)) : Bits k :=
  Bits.code k (f (zero (n+1)) % (H/2^n+1))

theorem enough {n H k : Nat} (room : H/2^n+1 ≤ 2^k) :
    CompleteReport H (residual n H k) := by
  intro f g size same sent
  have bound := mass_bound (forced same)
  rw [size] at bound
  have fit (x : Nat) : x%(H/2^n+1) < 2^k :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.zero_lt_succ _)) room
  have eq := congrArg (Bits.value k) sent
  unfold residual at eq
  rw [Bits.value_code k (fit _),Bits.value_code k (fit _)] at eq
  exact one_cell same _ (mod_short (Nat.lt_succ_of_le bound) eq)

theorem required {n H k : Nat} {send : Hist (n+1) → Bits k} (ok : CompleteReport H send) :
    H/2^n+1 ≤ 2^k := by
  let width := H/2^n+1
  let enc := fun i : Fin width => send (fiber n H i.val)
  have inj : (List.finRange width).Pairwise (fun i j => enc i ≠ enc j) := by
    apply (Counting.distinct_fin _).imp
    intro i j ne compare
    have l : i.val ≤ H/2^n := Nat.le_of_lt_succ i.isLt
    have r : j.val ≤ H/2^n := Nat.le_of_lt_succ j.isLt
    have eq := ok _ _ (fiber_size l) (invisible (fiber_diff l r)) compare
    exact ne (Fin.ext (fiber_injective l r eq))
  have size := Bits.injection_bound enc inj
  rwa [List.length_finRange] at size

theorem supplement_iff (n H k : Nat) :
    (∃ send : Hist (n+1) → Bits k, CompleteReport H send) ↔ H/2^n + 1 ≤ 2^k :=
  ⟨fun ⟨_,h⟩ => required h,fun h => ⟨_,enough h⟩⟩

/-- Ten Boolean flags. Full joint reports of every nine suffice by
themselves through 511 observations. At 512 one extra parity bit suffices.
Even at a million observations, the worst case needs exactly 11 bits. -/
theorem ten_signals :
    (∃ r : Hist 10 → Bits 0, CompleteReport 511 r) ∧
    ¬ (∃ r : Hist 10 → Bits 0, CompleteReport 512 r) ∧
    (∃ r : Hist 10 → Bits 1, CompleteReport 512 r) ∧
    ¬ (∃ r : Hist 10 → Bits 10, CompleteReport 1000000 r) ∧
    (∃ r : Hist 10 → Bits 11, CompleteReport 1000000 r) := by
  simp only [supplement_iff]
  decide

end Delegation.Interaction
