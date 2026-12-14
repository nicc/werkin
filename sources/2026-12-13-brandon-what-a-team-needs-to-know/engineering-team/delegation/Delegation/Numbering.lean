import Delegation.Codebook
import Delegation.Memory

/-! A certificate for dense numbering of a machine's residual behaviors. -/
namespace Delegation.Memory

variable {S E Y M : Type} (t : Machine S E Y)

structure Numbering (c : Nat) where
  number : S → Nat
  repr : Nat → S
  bound : ∀ x, number x < c
  onto : ∀ i, i < c → number (repr i) = i
  same : ∀ x y, number x = number y ↔ Equivalent t x y

def Fits (n : Nat) := ∃ write : S → Bits n, Realizable t write
def Size (n : Nat) := ∃ write : S → Fin n, Realizable t write

namespace Numbering
variable {c : Nat} {t} (q : Numbering t c)

def collapse (encode : Nat → M) (decode : M → Nat) :=
  via t (encode ∘ q.number) (q.repr ∘ decode)

theorem optimum {encode : Nat → M} {decode : M → Nat}
    (round : ∀ i, i < c → decode (encode i) = i) :
    Canonical t (encode ∘ q.number) (q.collapse encode decode) := by
  have eq (s : S) : Equivalent t (q.repr (decode (encode (q.number s)))) s := by
    rw [round _ (q.bound _)]
    exact (q.same _ _).mp (q.onto _ (q.bound _))
  exact ⟨fun s => today _ (eq s),
    fun s e => congrArg encode ((q.same _ _).mpr (tomorrow _ (eq s) e))⟩

theorem separates {write : S → M} (works : Realizable t write) :
    (List.finRange c).Pairwise (fun i j => write (q.repr i.val) ≠ write (q.repr j.val)) := by
  obtain ⟨run,ok⟩ := works
  apply (Counting.distinct_fin _).imp
  intro i j ne eq
  have same := (q.same _ _).mpr (minimal _ ok eq)
  rw [q.onto _ i.isLt,q.onto _ j.isLt] at same
  exact ne (Fin.ext same)

include q in
theorem bits (b : Nat) : Fits t b ↔ c ≤ 2^b := by
  constructor
  · rintro ⟨write,ok⟩
    have h := Bits.injection_bound (fun i : Fin c => write (q.repr i.val)) (q.separates ok)
    rwa [List.length_finRange] at h
  · intro room
    have ok (i : Nat) (lt : i < c) : Bits.value b (Bits.code b i) = i :=
      Bits.value_code b (Nat.lt_of_lt_of_le lt room)
    exact ⟨_,_,canonical_accurate _ (q.optimum ok)⟩

include q in
theorem states (m : Nat) : Size t m ↔ c ≤ m := by
  constructor
  · rintro ⟨write,ok⟩
    have clean : ((List.finRange c).map (fun i => write (q.repr i.val))).Nodup :=
      List.pairwise_map.mpr (q.separates ok)
    simpa using Counting.pair_ne_bound clean
  · intro room
    have small := q.bound (q.repr 0)
    have pos : 0 < m := by omega
    let f := fun i => Fin.mk (i % m) (Nat.mod_lt _ pos)
    have ok (i : Nat) (lt : i < c) : (f i).val = i := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt room)
    exact ⟨_,_,canonical_accurate _ (q.optimum (encode := f) (decode := Fin.val) ok)⟩

end Numbering
end Delegation.Memory
