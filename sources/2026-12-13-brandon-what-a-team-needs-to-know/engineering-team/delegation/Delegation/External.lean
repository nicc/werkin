import Delegation.Eviction

namespace Delegation.Eviction
open Memory
variable {n k b m : Nat} {M : Type}

def Fits (n k b : Nat) := ∃ (write : Window → Bits b), ∃ run, Accurate n k write run
def States (n k m : Nat) := ∃ (write : Window → Fin m), ∃ run, Accurate n k write run

theorem representatives {write : Window → M} {run : Machine M Event Bool}
    (ok : Accurate n k write run) (pos : 0 < k) (le : k ≤ n) :
    (List.finRange (n+1)).Pairwise
      (fun i j => write (witness n k i.val) ≠ write (witness n k j.val)) := by
  apply (Counting.distinct_fin _).imp
  intro i j ne
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact separate ok pos le lt (Nat.le_of_lt_succ j.isLt)
  · exact (ne (Fin.ext eq)).elim
  · exact Ne.symm (separate ok pos le gt (Nat.le_of_lt_succ i.isLt))

theorem rename (f : Fin (n+1) → M) (g : M → Fin (n+1)) (agree : ∀ x, g (f x) = x) :
    Accurate n k (f ∘ start n) (via (count n k) f g) := by
  have canonical : Canonical (count n k) f (via (count n k) f g) := by
    constructor <;> simp [via,agree]
  intro w size events ys valid
  exact (congrFun (canonical_accurate _ canonical (start n w)) events).trans
    (enough n k w size events ys valid)

theorem bits (pos : 0 < k) (le : k ≤ n) (b : Nat) : Fits n k b ↔ n+1 ≤ 2^b := by
  constructor
  · rintro ⟨write,run,ok⟩
    have h := Bits.injection_bound (fun i : Fin (n+1) => write (witness n k i.val))
      (representatives ok pos le)
    rwa [List.length_finRange] at h
  · intro room
    let f := fun i : Fin (n+1) => Bits.code b i.val
    let g := fun x : Bits b => Fin.mk (Bits.value b x % (n+1)) (Nat.mod_lt _ (Nat.zero_lt_succ _))
    refine ⟨_,_,rename f g ?_⟩
    intro i
    apply Fin.ext
    change Bits.value b (Bits.code b i.val) % (n+1) = i.val
    rw [Bits.value_code _ (Nat.lt_of_lt_of_le i.isLt room),Nat.mod_eq_of_lt i.isLt]

theorem states (pos : 0 < k) (le : k ≤ n) (m : Nat) : States n k m ↔ n+1 ≤ m := by
  constructor
  · rintro ⟨write,run,ok⟩
    have on : ((List.finRange (n+1)).map (fun i => write (witness n k i.val))).Nodup :=
      List.pairwise_map.mpr (representatives ok pos le)
    have h := Counting.pair_ne_bound on
    simpa using h
  · intro room
    let f := fun i : Fin (n+1) => Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt room)
    let g := fun i : Fin m => Fin.mk (i.val % (n+1)) (Nat.mod_lt _ (Nat.zero_lt_succ _))
    exact ⟨_,_,rename f g (fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt))⟩

theorem example_ten_thousand :
    (¬ Rolling.Fits 10000 11 120 ∧ Rolling.Fits 10000 11 121) ∧
    ¬ Fits 10000 11 13 ∧ Fits 10000 11 14 := by
  refine ⟨Rolling.examples.2.1,?_⟩
  rw [bits (by decide) (by decide),bits (by decide) (by decide)]
  decide

end Delegation.Eviction
