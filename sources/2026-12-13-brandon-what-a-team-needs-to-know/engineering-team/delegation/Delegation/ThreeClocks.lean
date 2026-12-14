import Delegation.PublicSprint
import Delegation.Spacing

/-!
Three problems share a single gap. The minimum disclosure delay equals
the number of new observations needed to retire the discarded history
plus one. A supplemental bit pays for one observation during that handoff.
-/
namespace Delegation.Symmetric
open First Thresholds Gap

variable {A : Type} {n g c : Nat} {f : Nat → A} {K : Keys}

def Within (n : Nat) (f : Nat → A) (d c : Nat) :=
  ∃ (M : Type) (p : Protocol Nat M), Local (individuals n) p d ∧
    Computes p n d f ∧ Limit (individuals n) p d c

theorem best_time (e : Changes f K) (long : Largest n K g) (real : g < n) (d : Nat) :
    Within n f d (capacity n K) ↔ g+1 ≤ d := by
  constructor
  · rintro ⟨_,_,loc,v,lim⟩
    exact deadline long real e loc v lim
  · intro le
    exact ⟨Bool,_,fast e long le⟩

theorem bridge (e : Changes f K) (long : Largest n K g) (real : g < n) (b t : Nat) :
    Within n f (b+t+1) (capacity n K) ↔ Transfers n K b t := by
  rw [best_time e long real,time_storage long]
  omega

theorem trivial_time (e : Changes f K) (off : active n K = false) (d : Nat) :
    Within n f d 1 := by
  refine ⟨Unit,fun _ _ _ => (),fun _ _ _ _ _ _ _ _ => rfl,?_,?_⟩
  · intro x y _
    apply flat e (Bool.eq_false_iff.mp off)
    · simpa [tally] using List.length_filter_le x (List.range n)
    · simpa [tally] using List.length_filter_le y (List.range n)
  · intro rs h
    apply Counting.same_label ()
    exact h.imp (fun {_ _} ne _ => ne (fun _ _ _ _ => rfl))

theorem nonconstant {k : Nat} {ks : List Nat} (h : ordered n (k::ks) = true) :
    longest n (k::ks) < n := by
  have a := maximum h
  have b := length_bound a.1
  have on := ordered_active h
  apply Nat.lt_of_le_of_ne b
  intro eq
  have hole := a.1
  rw [eq] at hole
  exact inactive hole on

theorem tell_all {k : Nat} {ks : List Nat} (h : ordered n (k::ks) = true) (d : Nat) :
    Within n (labels (listKeys (k::ks))) d (measure n (k::ks)) ↔ longest n (k::ks)+1 ≤ d := by
  rw [measured h,best_time (changes_labels _) (maximum h) (nonconstant h)]

theorem single {k : Nat} (lo : 0 < k) (hi : k ≤ n) (d : Nat) :
    Within n (fun j => decide (k ≤ j)) d (measure n [k]) ↔ max k (n+1-k) ≤ d := by
  have h : ordered n [k] = true := ordered_cons.mpr ⟨lo,hi,rfl⟩
  have same : listKeys [k] = only k := by funext j; simp [listKeys,Join]
  have e : Changes (fun j => decide (k ≤ j)) (listKeys [k]) := same.symm ▸ threshold k
  rw [measured h,best_time e (maximum h) (nonconstant h),longest,longest]
  omega

theorem numbers (d : Nat) :
    (Within 10000 (fun j => decide (11 ≤ j)) d (measure 10000 [11]) ↔ 9990 ≤ d) ∧
    (Within 10000 (labels (listKeys cutoffs)) d (measure 10000 cutoffs) ↔ 9990 ≤ d) ∧
    (Within 100 (fun j => decide (51 ≤ j)) d (measure 100 [51]) ↔ 51 ≤ d) := by
  unfold cutoffs
  rw [single (by decide) (by decide),tell_all (by decide : ordered 10000 cutoffs = true),
    single (by decide) (by decide)]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end Delegation.Symmetric
