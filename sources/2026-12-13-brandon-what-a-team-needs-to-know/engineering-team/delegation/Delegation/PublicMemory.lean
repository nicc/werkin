import Delegation.PublicScan
import Delegation.PolicySpace

/-!
The public record needed to compute a symmetric decision under separate
ownership and the state needed to maintain that decision with only
arrivals have the same optimum. A particular protocol attains both.
-/
namespace Delegation.Symmetric
open First Memory Thresholds

variable {A : Type} {n : Nat} {f : Nat → A} {K : Keys} {x y : Run}

def Discuss (n : Nat) (f : Nat → A) (c : Nat) :=
  ∃ (d : Nat) (M : Type) (p : Protocol Nat M), Local (individuals n) p d ∧
    Computes p n d f ∧ Limit (individuals n) p d c

theorem residual_record (e : Changes f K) :
    Same (individuals n) (chair n K) n x y ↔
    Equivalent (meter n f) (snap n x) (snap n y) :=
  (record (Nat.le_refl _)).trans (transcript.trans ((coincidence e).symm.trans history.symm))

theorem capable (e : Changes f K) (n : Nat) : Computes (chair n K) n n f := by
  intro x y eq
  rw [← count,← count n y]
  exact today _ ((residual_record e).mp eq)

theorem bounded {c : Nat} (le : capacity n K ≤ c) : Limit (individuals n) (chair n K) n c := by
  intro rs distinct
  let label := fun r => Fin.mk (code n K (snap n r)) (in_range n K _)
  have clean : (rs.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply distinct.imp
    intro r t ne eq
    apply ne
    rw [record (Nat.le_refl _),transcript,← same_code]
    exact congrArg Fin.val eq
  have len := Counting.pair_ne_bound clean
  rw [List.length_map] at len
  exact Nat.le_trans len le

theorem public_cost (e : Changes f K) (n c : Nat) :
    Discuss n f c ↔ capacity n K ≤ c := by
  constructor
  · rintro ⟨_,_,_,loc,v,lim⟩; exact necessary e loc v lim
  · intro le
    exact ⟨n,Bool,chair n K,available _ _,capable e n,bounded le⟩

/-- One side quantifies over every deterministic distributed protocol.
The other side quantifies over every deterministic streaming implementation. -/
theorem correspondence (n : Nat) (f : Nat → A) (c : Nat) :
    Discuss n f c ↔ Size (meter n f) c := by
  classical
  rw [public_cost (exact_cuts f),states (exact_cuts f)]

theorem comm_bits (n : Nat) (f : Nat → A) (b : Nat) :
    Discuss n f (2^b) ↔ Fits (meter n f) b := by
  classical
  rw [public_cost (exact_cuts f),bits (exact_cuts f)]

def labels (K : Keys) (j : Nat) : {k // K k = true} → Bool :=
  fun k => decide (k.val ≤ j)

theorem changes_labels (K : Keys) : Changes (labels K) K := by
  intro j
  constructor
  · intro m eq
    have h := congrFun eq ⟨j+1,m⟩
    simp [labels] at h; omega
  · intro ne
    apply Classical.byContradiction
    intro no
    apply ne
    funext k
    have diff : k.val ≠ j+1 := fun h => no (h ▸ k.property)
    simp [labels,show (k.val ≤ j+1) = (k.val ≤ j) by apply propext; omega]

theorem many {ks : List Nat} (ord : ordered n ks = true) (c : Nat) :
    Discuss n (labels (listKeys ks)) c ↔ measure n ks ≤ c := by
  rw [public_cost (changes_labels _),measured ord]

theorem threshold (k : Nat) : Changes (fun j => decide (k ≤ j)) (only k) := by
  intro j
  simp [only]
  omega

theorem eleven : ¬ Discuss 10000 (fun j => decide (11 ≤ j)) (2^120) ∧
    Discuss 10000 (labels (listKeys cutoffs)) (2^121) := by
  rw [public_cost (threshold 11),many (by decide : ordered 10000 cutoffs = true)]
  have e : listKeys [11] = only 11 := by funext j; simp [listKeys,Join]
  rw [← e,← measured (by decide : ordered 10000 [11] = true)]
  decide

end Delegation.Symmetric
