import Delegation.Slack

/-!
A finite sweep over source gaps. Each candidate price depends on the
new thresholds in that gap only, expanded just far enough to cover
the possible counts in the arriving events.
-/
namespace Delegation.Grace
open Thresholds Retool

def expand (targets : List Nat) (t : Nat) : Keys :=
  fun i => targets.any fun j => decide (i ≤ j ∧ j ≤ i+t)

theorem member (keys : List Nat) (i : Nat) : listKeys keys i = true ↔ i ∈ keys := by
  induction keys with
  | nil => simp [listKeys]
  | cons k ks ih => simp [listKeys,Join,only,ih,or_comm]

theorem expansion (targets : List Nat) (t : Nat) :
    expand targets t = rolled t (listKeys targets) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [spectrum,expand,List.any_eq_true]
  simp only [decide_eq_true_eq,member]
  exact ⟨fun ⟨j,h,a,b⟩ => ⟨j,a,b,h⟩,fun ⟨j,a,b,h⟩ => ⟨j,h,a,b⟩⟩

def scan (L : Keys) : Nat → List Nat
  | 0 => []
  | n+1 => if L (n+1) then (n+1)::scan L n else scan L n

theorem scanned (L : Keys) (n : Nat) :
    ordered n (scan L n) = true ∧ peak (scan L n) ≤ n ∧
    ∀ i, 0 < i → i ≤ n → listKeys (scan L n) i = L i := by
  induction n with
  | zero => exact ⟨rfl,Nat.zero_le _,fun _ _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨ok,lt,agree⟩ := ih
    rw [scan]
    split
    · rename_i yes
      refine ⟨ordered_cons.mpr ⟨by omega,Nat.le_refl _,Gap.resize ok (by omega)⟩,Nat.le_refl _,?_⟩
      intro i lo hi
      by_cases hit : i = n+1
      · simp [listKeys,Join,only,hit,yes]
      · simp [listKeys,Join,only,hit,agree _ lo (by omega : i ≤ n)]
    · rename_i no
      refine ⟨Gap.resize ok (by omega),by omega,?_⟩
      intro i lo hi
      by_cases hit : i = n+1
      · rw [hit,(top ok).2 _ (by omega),Bool.eq_false_iff.mpr no]
      · exact agree i lo (by omega)

theorem scan_count (L : Keys) (n : Nat) :
    measure n (scan L n) = capacity n L :=
  (measured (scanned L n).1).trans (local_counts _ (scanned L n).2.2)

def localPrice (L : Keys) (t p r : Nat) :=
  measure (r-t) (scan (offset L p) (r-t))

def cost (L : Keys) (t : Nat) : Nat → List Nat → Nat
  | n,[] => localPrice L t 0 n
  | n,k::ks => max (localPrice L t k (n-k)) (cost L t (k-1) ks)

variable {n b t : Nat} {L : Keys} {ks ls : List Nat}

theorem contained {p q r g : Nat} (left : q ≤ p) (right : p+r ≤ q+g) :
    capacity (r-t) (offset L p) ≤ capacity (g-t) (offset L q) := by
  by_cases alive : t < r
  · have shift : offset L p = offset (offset L q) (p-q) := by
      funext i
      simp only [offset,show i+(p-q)+q = i+p by omega]
    rw [shift]
    exact inside _ (by omega)
  · rw [Nat.sub_eq_zero_of_le (by omega),capacity]
    exact nonzero _ _

theorem reduces_to_cost (sorted : ordered n ks = true) :
    Transfer n (listKeys ks) L b t ↔ cost (rolled t L) t n ks ≤ 2^b := by
  rw [intervals]
  induction ks generalizing n with
  | nil =>
    rw [cost,localPrice,scan_count]
    constructor
    · exact fun h => h 0 _ (by omega) (fun _ _ _ => rfl)
    · intro h p r fits _
      exact Nat.le_trans (contained (Nat.zero_le p) (by omega : p+r ≤ 0+n)) h
  | cons k ks ih =>
    obtain ⟨lt,le,tl⟩ := ordered_cons.mp sorted
    have below {p r : Nat} (fits : p+r ≤ k-1) :
        Bare (listKeys (k::ks)) p r ↔ Bare (listKeys ks) p r := by
      constructor
      · intro bare i lo hi
        simpa [listKeys,Join,only,show i ≠ k by omega] using bare i lo hi
      · intro bare i lo hi
        simp [listKeys,Join,only,bare i lo hi,show i ≠ k by omega]
    rw [cost,localPrice,scan_count,Nat.max_le,← ih (Gap.resize tl (by omega : peak ks ≤ k-1))]
    constructor
    · intro ok
      constructor
      · apply ok _ _ (by omega)
        intro i big _
        simp [listKeys,Join,only,(top tl).2 i (by omega),show i ≠ k by omega]
      · intro p r fits bare
        exact ok _ _ (by omega : p+r ≤ n) ((below fits).mpr bare)
    · rintro ⟨above,small⟩ p r fits bare
      by_cases big : k ≤ p
      · exact Nat.le_trans (contained big (by omega : p+r ≤ k+(n-k))) above
      have limit : p+r ≤ k-1 := by
        by_cases span : k ≤ p+r
        · have h := bare k (by omega) span
          simp [listKeys,Join,only] at h
        omega
      exact small _ _ limit ((below limit).mp bare)

def bill (n : Nat) (ks ls : List Nat) (t : Nat) := digits (cost (expand ls t) t n ks)

theorem delayed (sorted : ordered n ks = true) :
    Transfer n (listKeys ks) (listKeys ls) b t ↔ bill n ks ls t ≤ b := by
  rw [reduces_to_cost sorted,bill,digits_iff,expansion]

end Delegation.Grace
