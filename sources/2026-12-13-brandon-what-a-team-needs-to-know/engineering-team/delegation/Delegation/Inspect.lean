import Delegation.Precision
import Delegation.Release

/-!
Validate an arbitrary collection of released sheets and synthesize
counterexamples. Off-range positions are ignored. On a coherent deck
the complete set of possible tallies is an arithmetic progression.
-/
namespace Delegation.Interaction
open Fingerprint

def clean (n : Nat) (ds : Deck (n+1)) : Deck (n+1) :=
  fun i x => if i < n+1 then ds i x else 0

def agrees (n : Nat) (ds : Deck (n+1)) (f : Hist (n+1)) :=
  (List.range (n+1)).all (fun i => (Bits.all n).all
    (fun x => decide (publish (n+1) f i x = ds i x)))

theorem agrees_iff (n : Nat) (ds : Deck (n+1)) (f : Hist (n+1)) :
    agrees n ds f = true ↔ publish (n+1) f = clean n ds := by
  simp only [agrees,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro ok
    funext i x
    by_cases h : i < n+1
    · rw [clean,if_pos h]
      exact ok i h _ (Bits.complete _)
    · simp [publish,clean,h]
  · intro full i hi x _
    rw [full,clean,if_pos hi]

def start (n : Nat) (ds : Deck (n+1)) := rebuild _ ds (low n ds)
def finish (n : Nat) (ds : Deck (n+1)) := rebuild _ ds (high n ds)

theorem start_ok (n : Nat) (f : Hist (n+1)) :
    let ds := publish (n+1) f
    publish _ (start n ds) = ds ∧ start n ds (zero _) = low n ds := by
  have le := contains n f
  have h := realized f ((range_iff n f _).mpr ⟨Nat.le_refl _,Nat.le_trans le.1 le.2⟩)
  exact ⟨published.mpr h.1,h.2⟩

theorem finish_ok (n : Nat) (f : Hist (n+1)) :
    let ds := publish (n+1) f
    publish _ (finish n ds) = ds ∧ finish n ds (zero _) = high n ds := by
  have le := contains n f
  have h := realized f ((range_iff n f _).mpr ⟨Nat.le_trans le.1 le.2,Nat.le_refl _⟩)
  exact ⟨published.mpr h.1,h.2⟩

def valid (n : Nat) (ds : Deck (n+1)) := agrees n ds (start n (clean n ds))

theorem valid_iff (n : Nat) (ds : Deck (n+1)) :
    valid n ds = true ↔ ∃ f, publish (n+1) f = clean n ds := by
  rw [valid,agrees_iff]
  constructor
  · intro h
    exact ⟨_,h⟩
  · rintro ⟨f,eq⟩
    rw [← eq]
    exact (start_ok n f).1

/-- Every step in the progression is attained by a concrete joint table. -/
theorem spectrum (n : Nat) (f : Hist (n+1)) (p : Test (n+1)) (v : Nat) :
    let ds := publish (n+1) f
    (∃ g, publish _ g = ds ∧ tally _ p g = v) ↔
      ∃ i, i < width n ds ∧ (v : Int) =
        (tally _ p (start n ds) : Int) + (i : Int)*contrast _ p := by
  intro ds
  have s := start_ok n f
  have aligns (g : Hist (n+1)) (eq : publish (n+1) g = ds) :
      (tally _ p g : Int) - tally _ p (start n ds) =
      ((g (zero _) : Int)-low n ds)*contrast _ p := by
    have same := published.mp (eq.trans s.1.symm)
    have resp := response (forced same) p
    rw [offset,s.2] at resp
    exact resp
  constructor
  · rintro ⟨g,eq,rfl⟩
    have r := contains n g
    rw [eq] at r
    refine ⟨g (zero _) - low n ds,by unfold width; omega,?_⟩
    have h := aligns g eq
    rw [Int.ofNat_sub r.1]
    omega
  · rintro ⟨i,bound,eq⟩
    have le : low n ds ≤ high n ds := Nat.le_trans (contains n f).1 (contains n f).2
    unfold width at bound
    have range : low n ds ≤ low n ds+i ∧ low n ds+i ≤ high n ds := by omega
    obtain ⟨g,same,point⟩ := (anchor_iff n f _).mpr range
    have pub := published.mpr same
    refine ⟨g,pub,?_⟩
    have h := aligns g pub
    rw [point,Int.natCast_add,show (low n ds : Int)+i-low n ds = i by omega] at h
    omega

def endpoints (n : Nat) (ds : Deck (n+1)) (p : Test (n+1)) :=
  let x := tally _ p (start n ds)
  let y := tally _ p (finish n ds)
  (min x y,max x y)

theorem extrema (n : Nat) (f : Hist (n+1)) (p : Test (n+1)) :
    let ds := publish (n+1) f
    let e := endpoints n ds p
    (∀ g, publish _ g = ds → e.1 ≤ tally _ p g ∧ tally _ p g ≤ e.2) ∧
    (∃ g, publish _ g = ds ∧ tally _ p g = e.1) ∧
    (∃ g, publish _ g = ds ∧ tally _ p g = e.2) := by
  intro ds e
  have l : publish _ (start n ds) = ds := (start_ok n f).1
  have u : publish _ (finish n ds) = ds := (finish_ok n f).1
  constructor
  · intro g eq
    have span := contains n g
    rw [eq] at span
    have a : (start n ds) (zero _) = low n ds := (start_ok n f).2
    have b : (finish n ds) (zero _) = high n ds := (finish_ok n f).2
    have first := response (forced (published.mp (eq.trans l.symm))) p
    have second := response (forced (published.mp (u.trans eq.symm))) p
    rw [offset,a] at first
    rw [offset,b] at second
    have x : 0 ≤ (g (zero _) : Int) - low n ds := by omega
    have y : 0 ≤ (high n ds : Int) - g (zero _) := by omega
    dsimp only [e,endpoints]
    by_cases positive : 0 ≤ contrast _ p
    · have := Int.mul_nonneg x positive
      have := Int.mul_nonneg y positive
      omega
    · have neg : contrast _ p ≤ 0 := by omega
      have := Int.mul_nonpos_of_nonneg_of_nonpos x neg
      have := Int.mul_nonpos_of_nonneg_of_nonpos y neg
      omega
  · dsimp only [e,endpoints]
    rcases Nat.le_total (tally _ p (start n ds)) (tally _ p (finish n ds)) with le|ge
    · exact ⟨⟨_,l,(Nat.min_eq_left le).symm⟩,⟨_,u,(Nat.max_eq_right le).symm⟩⟩
    · exact ⟨⟨_,u,(Nat.min_eq_right ge).symm⟩,⟨_,l,(Nat.max_eq_left ge).symm⟩⟩

end Delegation.Interaction
