import Delegation.Bits
import Delegation.Transcript

/-!
Exact version agreement. The left participant must decide whether the
local values match. All inputs are possible. There is no global oracle,
pre-shared version registry, randomized error, or signaling through timing.
-/
namespace Delegation.Distributed
variable {W I L A : Type}

/-- Broadcast a local n-bit value and then continue. -/
def relay (i : I) : (n : Nat) → (L → Bits n) → (Bits n → Protocol I L A) → Protocol I L A
  | 0, _, k => k ()
  | n+1, packet, k =>
    let head := fun v => (packet v : Bool × Bits n).1
    let tail := fun v => (packet v : Bool × Bits n).2
    .ask (i,head)
      (relay i n tail (fun rest => k (false,rest)))
      (relay i n tail (fun rest => k (true,rest)))

theorem relay_output (w : Work W I L A) (x : W) (i : I) (n : Nat)
    (packet : L → Bits n) (k : Bits n → Protocol I L A) :
    output w x (relay i n packet k) = output w x (k (packet (w.view i x))) := by
  induction n with
  | zero =>
    have eq : packet (w.view i x) = () := Subsingleton.elim (α := Unit) _ _
    rw [eq]; rfl
  | succ n ih =>
    simp only [relay,output,bit,ih]
    change (if (packet (w.view i x) : Bool × Bits n).1 then _ else _) = _
    generalize packet (w.view i x) = pair
    change Bool × Bits n at pair
    rcases pair with ⟨b,rest⟩
    cases b <;> rfl

theorem relay_charge (w : Work W I L A) (x : W) (i : I) (n : Nat)
    (packet : L → Bits n) (k : Bits n → Protocol I L A) :
    charge w x (relay i n packet k) =
      n * (w.extra i + 1) + charge w x (k (packet (w.view i x))) := by
  induction n with
  | zero =>
    have eq : packet (w.view i x) = () := Subsingleton.elim (α := Unit) _ _
    rw [eq,Nat.zero_mul,Nat.zero_add]; rfl
  | succ n ih =>
    simp only [relay,charge,bit,ih]
    generalize packet (w.view i x) = pair
    change Bool × Bits n at pair
    rcases pair with ⟨b,rest⟩
    cases b <;> simp [Nat.succ_mul] <;> omega

end Delegation.Distributed

namespace Delegation.Equality
open Distributed

def check (L : Type) [DecidableEq L] : Work (L × L) Bool L Bool where
  view i pair := if i then pair.2 else pair.1
  joint pair a := a false == decide (pair.1 = pair.2)
  extra _ := 0

theorem diagonal_trap {L : Type} [DecidableEq L] {a b : L} (ne : a ≠ b) :
    Trap (check L) (a,a) (b,b) := by
  refine ⟨(a,b), ?_, false, rfl, ?_⟩
  · intro i
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro f g hf hg
    simp [check,ne] at hf hg
    simp [hf,hg]

/-- Bound only the successful matches. Distinct values on which the
two sides agree must already have distinct public transcripts. -/
theorem diagonal_lower {n b : Nat} (p : Protocol Bool (Bits n) Bool)
    (correct : ∀ x, (check (Bits n)).joint x (output (check (Bits n)) x p) = true)
    (fastMatches : ∀ a, charge (check (Bits n)) (a,a) p ≤ b) : n ≤ b := by
  let diagonal := (Bits.all n).map (fun a => (a,a))
  have traps : diagonal.Pairwise (Trap (check (Bits n))) := by
    exact List.Pairwise.map _ (fun _ _ ne => diagonal_trap ne) (Bits.distinct n)
  have lower := fooling_bound (check (Bits n)) (b := b) traps correct (by
    intro x mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact fastMatches a)
  simp [diagonal,Bits.size] at lower
  exact Counting.two_reflect lower

def sendRight (n : Nat) : Protocol Bool (Bits n) Bool :=
  relay true n id (fun sent => .stop (fun _ own => decide (own = sent)))

theorem upper (n : Nat) (x : Bits n × Bits n) :
    (check (Bits n)).joint x (output (check (Bits n)) x (sendRight n)) = true ∧
    charge (check (Bits n)) x (sendRight n) = n := by
  unfold sendRight
  rw [relay_output,relay_charge]
  simp [output,charge,check]

/-- The decision itself has two values, but computing it with private
n-bit inputs has exact deterministic worst-case communication n. -/
theorem exact_bits (n b : Nat) :
    (∃ p : Protocol Bool (Bits n) Bool, ∀ x,
      (check (Bits n)).joint x (output (check (Bits n)) x p) = true ∧
      charge (check (Bits n)) x p ≤ b) ↔ n ≤ b := by
  constructor
  · rintro ⟨p,h⟩
    exact diagonal_lower p (fun x => (h x).1) (fun a => (h (a,a)).2)
  · intro le
    exact ⟨sendRight n,fun x => ⟨(upper n x).1, by rw [(upper n x).2]; exact le⟩⟩

end Delegation.Equality
