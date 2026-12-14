import Delegation.Band
import Delegation.Combinations

/-!
Exact persistent memory for one Boolean alarm on a sliding window.
Upper bound by a runnable fixed-weight code. The lower bound allows
arbitrary deterministic updates and does not demand canonical codes.
-/
namespace Delegation.Rolling
open Memory Bits
variable {n k b m : Nat}

def tag (n k : Nat) (x : Bits n) : Bits (n+1) :=
  let c := compress n k x
  (decide (weight n c < k),c)

def untag (n : Nat) (x : Bits (n+1)) : Bits n := (x : Bool × Bits n).2

theorem layer_tag (hi : k ≤ n+1) (x : Bits n) : weight (n+1) (tag n k x) = k := by
  have h := (compress_spec n k x hi).1
  unfold Band at h
  unfold tag
  by_cases less : weight n (compress n k x) < k
  · simp [less,weight]; omega
  · simp [less,weight]; omega

theorem band_of_layer {x : Bits (n+1)} (h : weight (n+1) x = k) :
    Band n k (untag n x) := by
  change Bool × Bits n at x
  rcases x with ⟨_|_,t⟩
  · exact Or.inl h
  · exact Or.inr h

theorem untag_inj {x y : Bits (n+1)} (hx : weight (n+1) x = k)
    (hy : weight (n+1) y = k) (same : untag n x = untag n y) : x = y := by
  change Bool × Bits n at x y
  obtain ⟨a,x⟩ := x
  obtain ⟨c,y⟩ := y
  change x = y at same
  subst y
  cases a <;> cases c <;> simp [weight] at hx hy ⊢ <;> omega

theorem distinguish {M : Type} {write : Bits n → M} {run : Machine M Bool Bool}
    (ok : Accurate (alarm n k) write run) (x y : Bits (n+1))
    (hx : weight (n+1) x = k) (hy : weight (n+1) y = k)
    (same : write (untag n x) = write (untag n y)) : x = y :=
  untag_inj hx hy (unique (band_of_layer hx) (band_of_layer hy)
    (observable (minimal _ ok same)))

def encode (n k b : Nat) (x : Bits n) :=
  Combinations.pack (n+1) k b (tag n k x)
def decode (n k b : Nat) (a : Bits b) : Bits n :=
  untag n (Combinations.read (n+1) k b a)

def monitor (n k b : Nat) := via (alarm n k) (encode n k b) (decode n k b)

theorem decodes (hi : k ≤ n+1) (room : choose (n+1) k ≤ 2^b) (x : Bits n) :
    decode n k b (encode n k b x) = compress n k x := by
  unfold decode encode
  rw [Combinations.roundtrip room (layer_tag hi x)]
  rfl

theorem exact_monitor (hi : k ≤ n+1) (room : choose (n+1) k ≤ 2^b) :
    Canonical (alarm n k) (encode n k b) (monitor n k b) := by
  constructor
  · intro s
    change (alarm n k).report (decode n k b (encode n k b s)) = _
    rw [decodes hi room]
    exact present (compress_spec n k s hi).2
  · intro s e
    change encode n k b (shift n (decode n k b (encode n k b s)) e) =
      encode n k b (shift n s e)
    rw [decodes hi room]
    have eq := (complete_invariant hi).mp (next (compress_spec n k s hi).2 e)
    simp only [encode,tag,eq]

def Fits (n k b : Nat) := ∃ write : Bits n → Bits b, Realizable (alarm n k) write
def States (n k m : Nat) := ∃ write : Bits n → Fin m, Realizable (alarm n k) write

theorem bits (hi : k ≤ n+1) (b : Nat) :
    Fits n k b ↔ choose (n+1) k ≤ 2^b := by
  constructor
  · rintro ⟨write,run,ok⟩
    exact Combinations.converse (fun x => write (untag n x)) (distinguish ok)
  · intro le
    exact ⟨_,_,canonical_accurate _ (exact_monitor hi le)⟩

theorem states (hi : k ≤ n+1) (m : Nat) :
    States n k m ↔ choose (n+1) k ≤ m := by
  constructor
  · rintro ⟨write,run,ok⟩
    let xs := layer (n+1) k
    have nd : xs.Nodup := List.Pairwise.filter _ (distinct _)
    have inj : (xs.map (fun x => write (untag n x))).Nodup := by
      apply List.pairwise_map.mpr
      apply nd.imp_of_mem
      intro x y hx hy different same
      exact different (distinguish ok x y ((layer_mem _).mp hx) ((layer_mem _).mp hy) same)
    have size := Counting.pair_ne_bound inj
    simpa [xs,layer_size] using size
  · intro enough
    let store : Bits n → Fin m := fun x =>
      ⟨Combinations.rank (n+1) k (tag n k x),
        Nat.lt_of_lt_of_le (Combinations.properties (layer_tag hi x)).1 enough⟩
    let read : Fin m → Bits n := fun i => untag n (Combinations.word (n+1) k i.val)
    refine ⟨store,_,roundtrip (alarm n k) store read ?_⟩
    intro x
    have eq : read (store x) = compress n k x := by
      simp only [read,store,(Combinations.properties (layer_tag hi x)).2]
      rfl
    rw [eq]
    exact indistinguishable (compress_spec n k x hi).2

theorem sufficient_now_insufficient_later :
    (alarm 3 2).report (true,(false,(false,()))) =
      (alarm 3 2).report (false,(false,(true,()))) ∧
    response (alarm 3 2) (true,(false,(false,()))) [true] ≠
      response (alarm 3 2) (false,(false,(true,()))) [true] := by decide

theorem least_bits (hi : k ≤ n+1)
    (bounds : 2^b < fastChoose (n+1) k ∧ fastChoose (n+1) k ≤ 2^(b+1)) :
    ¬ Fits n k b ∧ Fits n k (b+1) := by
  rw [bits hi,bits hi,← fastChoose_eq]
  omega

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem examples :
    (¬ Fits 10000 1 13 ∧ Fits 10000 1 14) ∧
    (¬ Fits 10000 11 120 ∧ Fits 10000 11 121) ∧
    (¬ Fits 10000 101 809 ∧ Fits 10000 101 810) ∧
    (¬ Fits 100 51 97 ∧ Fits 100 51 98) := by
  exact ⟨least_bits (by decide) (by decide),least_bits (by decide) (by decide),
    least_bits (by decide) (by decide),least_bits (by decide) (by decide)⟩

end Delegation.Rolling
