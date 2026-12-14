import Delegation.Numbering
import Delegation.Thresholds

/-!
Many stakeholders may choose different cutoffs for the same incoming
signal. The exact number of states exhibits diminishing marginal returns.
Rounding up to whole bits destroys this guarantee.
-/
namespace Delegation.Thresholds
open Memory

def numbering (n : Nat) (K : Keys) : Numbering (watch n K) (capacity n K) where
  number := code n K
  repr := word n K
  bound := in_range n K
  onto _ := all_labels n K
  same _ _ := same_code.trans equivalent.symm

theorem exact_bits (n : Nat) (K : Keys) (b : Nat) :
    Fits (watch n K) b ↔ capacity n K ≤ 2^b := (numbering n K).bits b

theorem exact_states (n : Nat) (K : Keys) (m : Nat) :
    Size (watch n K) m ↔ capacity n K ≤ m := (numbering n K).states m

def Join (K L : Keys) : Keys := fun i => K i || L i
def Meet (K L : Keys) : Keys := fun i => K i && L i
def Included (K L : Keys) := ∀ i, K i = true → L i = true

theorem children {n : Nat} {K : Keys} (off : active (n+1) K = false) :
    active n K = false ∧ active n (lower K) = false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨i,pos,le,mem⟩ := active_iff.mp hit
    rw [active_iff.mpr ⟨i,pos,by omega,mem⟩] at off
    contradiction
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨i,pos,le,mem⟩ := active_iff.mp hit
    rw [active_iff.mpr ⟨i+1,by omega,by omega,mem⟩] at off
    contradiction

theorem dormant {n : Nat} {K : Keys} (off : active n K = false) : capacity n K = 1 := by
  cases n with
  | zero => rfl
  | succ n => rw [capacity,off]; rfl

theorem recursion (n : Nat) (K : Keys) :
    capacity (n+1) K + 1 =
      capacity n K + capacity n (lower K) + Rolling.digit (active (n+1) K) := by
  cases on : active (n+1) K
  · obtain ⟨a,b⟩ := children on
    rw [dormant on,dormant a,dormant b]
    rfl
  · rw [capacity,if_pos on]; rfl

theorem monotone_active {K L : Keys} (incl : Included K L) (n : Nat) :
    active n K = true → active n L = true := by
  intro yes
  obtain ⟨i,p,h,k⟩ := active_iff.mp yes
  exact active_iff.mpr ⟨i,p,h,incl i k⟩

theorem monotone {K L : Keys} (incl : Included K L) (n : Nat) :
    capacity n K ≤ capacity n L := by
  induction n generalizing K L with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := ih incl
    have b := ih (K := lower K) (L := lower L) (fun i => incl (i+1))
    have d := monotone_active incl (n+1)
    have e : Rolling.digit (active (n+1) K) ≤ Rolling.digit (active (n+1) L) := by
      unfold Rolling.digit
      split <;> split <;> simp_all
    have := recursion n K
    have := recursion n L
    omega

theorem active_union (K L : Keys) (n : Nat) :
    active n (Join K L) = (active n K || active n L) := by
  apply Bool.eq_iff_iff.mpr
  rw [active_iff,Bool.or_eq_true,active_iff,active_iff]
  constructor
  · rintro ⟨i,p,h,k⟩
    rcases Bool.or_eq_true _ _ |>.mp k with a|b
    · exact .inl ⟨i,p,h,a⟩
    · exact .inr ⟨i,p,h,b⟩
  · rintro (⟨i,p,h,k⟩|⟨i,p,h,k⟩) <;> exact ⟨i,p,h,by simp [Join,k]⟩

theorem active_cover (K L : Keys) (n : Nat) :
    Rolling.digit (active n (Join K L)) + Rolling.digit (active n (Meet K L)) ≤
    Rolling.digit (active n K) + Rolling.digit (active n L) := by
  have le := monotone_active (K := Meet K L) (L := K) (fun _ h => (Bool.and_eq_true _ _ |>.mp h).1) n
  have re := monotone_active (K := Meet K L) (L := L) (fun _ h => (Bool.and_eq_true _ _ |>.mp h).2) n
  rw [active_union]
  cases a : active n K <;> cases b : active n L <;> cases c : active n (Meet K L) <;>
    simp_all [Rolling.digit]

theorem submodular (n : Nat) (K L : Keys) :
    capacity n (Join K L) + capacity n (Meet K L) ≤ capacity n K + capacity n L := by
  induction n generalizing K L with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have l := ih K L
    have r : capacity n (lower (Join K L)) + capacity n (lower (Meet K L)) ≤
        capacity n (lower K) + capacity n (lower L) := ih (lower K) (lower L)
    have active := active_cover K L (n+1)
    have := recursion n (Join K L)
    have := recursion n (Meet K L)
    have := recursion n K
    have := recursion n L
    omega

def cost (n : Nat) (K : Keys) (b : Nat) :=
  Fits (watch n K) b ∧ ¬ Fits (watch n K) (b-1)

theorem rounding :
    let K := Join (only 2) (only 3)
    let L := Join (only 3) (only 7)
    capacity 7 K = 63 ∧ capacity 7 L = 60 ∧ capacity 7 (Meet K L) = 56 ∧
    capacity 7 (Join K L) = 67 ∧
    cost 7 K 6 ∧ cost 7 L 6 ∧ cost 7 (Meet K L) 6 ∧ cost 7 (Join K L) 7 := by
  simp only [cost,exact_bits]
  decide

end Delegation.Thresholds
