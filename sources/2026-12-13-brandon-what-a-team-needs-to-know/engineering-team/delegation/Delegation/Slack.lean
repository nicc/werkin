import Delegation.Retirement

/-!
The price of a timed migration can be computed on each old gap before
shifting the thresholds. A threshold right next to the old boundary
provides an exact example of long plateaus in the price of waiting.
-/
namespace Delegation.Grace
open Thresholds Retool

variable {p g n b t k : Nat} {K L : Keys}

theorem intervals (n : Nat) (K L : Keys) (b t : Nat) :
    Transfer n K L b t ↔
      ∀ p g, p+g ≤ n → Bare K p g → capacity (g-t) (offset (rolled t L) p) ≤ 2^b := by
  rw [frontier,← exact_price,hardest]
  constructor
  · intro ok p g fits bare
    by_cases pos : t < g
    · have inside : Bare (rolled t K) p (g-t) :=
        (bare_roll (by omega)).mpr (by rwa [Nat.sub_add_cancel (by omega)])
      exact ok p _ (by omega) inside
    · rw [Nat.sub_eq_zero_of_le (by omega),capacity]
      exact Nat.one_le_two_pow
  · intro ok p r fits bare
    by_cases pos : 0 < r
    · have enough := ok p (r+t) (by omega) ((bare_roll pos).mp bare)
      rwa [Nat.add_sub_cancel] at enough
    · rw [show r = 0 by omega,capacity]
      exact Nat.one_le_two_pow

def Maximal (n : Nat) (K : Keys) (p g : Nat) :=
  p+g ≤ n ∧ Bare K p g ∧ (0 < p → K p = true) ∧ (p+g < n → K (p+g+1) = true)

theorem within {q r : Nat} (maximal : Maximal n K p g)
    (fits : q+r ≤ n) (bare : Bare K q r)
    (iq : q < k) (rq : k ≤ q+r) (ip : p < k) (rp : k ≤ p+g) : p ≤ q ∧ q+r ≤ p+g := by
  constructor
  · apply Nat.le_of_not_gt
    intro bad
    exact Bool.false_ne_true ((bare p bad (by omega)).symm.trans (maximal.2.2.1 (by omega)))
  · apply Nat.le_of_not_gt
    intro bad
    exact Bool.false_ne_true ((bare (p+g+1) (by omega) bad).symm.trans (maximal.2.2.2 (by omega)))

theorem localized (maximal : Maximal n K p g)
    (new : ∀ i, 0 < i → i ≤ n → K i = false → L i = true → p < i ∧ i ≤ p+g) :
    Transfer n K L b t ↔ capacity (g-t) (offset (rolled t L) p) ≤ 2^b := by
  rw [intervals]
  constructor
  · exact fun ok => ok p _ maximal.1 maximal.2.1
  · intro ok q r fits bare
    by_cases missed : Bare L q r
    · by_cases pos : t < r
      · have reduced : Bare (rolled t L) q (r-t) :=
          (bare_roll (by omega)).mpr (by rwa [Nat.sub_add_cancel (by omega)])
        exact Nat.le_trans (no_charge.mpr reduced) Nat.one_le_two_pow
      · rw [Nat.sub_eq_zero_of_le (by omega),capacity]
        exact Nat.one_le_two_pow
    unfold Bare at missed
    have touch : ∃ i, q < i ∧ i ≤ q+r ∧ L i = true := by
      apply Classical.byContradiction
      intro none
      exact missed (fun i lo hi => Bool.eq_false_iff.mpr (fun hit => none ⟨i,lo,hi,hit⟩))
    obtain ⟨i,lo,hi,hit⟩ := touch
    obtain ⟨ip,rp⟩ := new i (by omega) (by omega) (bare _ lo hi) hit
    obtain ⟨left,right⟩ := within maximal fits bare lo hi ip rp
    by_cases pos : t < r
    · have offset_eq : offset (rolled t L) q = offset (offset (rolled t L) p) (q-p) := by
        funext j
        simp only [offset,show j+(q-p)+p = j+q by omega]
      rw [offset_eq]
      exact Nat.le_trans (inside _ (by omega : q-p+(r-t) ≤ g-t)) ok
    · rw [Nat.sub_eq_zero_of_le (by omega),capacity]
      exact Nat.one_le_two_pow

theorem edge (maximal : Maximal n K p g) (nonempty : 0 < g)
    (which : k = p+1 ∨ k = p+g) (b t : Nat) :
    Transfer n K (only k) b t ↔ g-t+1 ≤ 2^b := by
  have new : ∀ i, 0 < i → i ≤ n → K i = false → only k i = true → p < i ∧ i ≤ p+g := by
    intro i _ _ _ hit
    simp only [only,decide_eq_true_eq] at hit
    omega
  rw [localized maximal new]
  have select (i : Nat) : offset (rolled t (only k)) p i = true ↔ i+p ≤ k ∧ k ≤ i+p+t := by
    rw [offset,spectrum]
    simp [only]
  rcases which with low|high
  · have eq : capacity (g-t) (offset (rolled t (only k)) p) = capacity (g-t) (only 1) := by
      apply local_counts
      intro i lo _
      apply Bool.eq_iff_iff.mpr
      rw [select,only,decide_eq_true_eq]; omega
    rw [eq,single _ _ (by omega),choose_one]
  · have eq : capacity (g-t) (offset (rolled t (only k)) p) = capacity (g-t) (only (g-t)) := by
      apply local_counts
      intro i lo hi
      apply Bool.eq_iff_iff.mpr
      rw [select,only,decide_eq_true_eq]; omega
    rw [eq,single _ _ (by omega),symmetry (g-t) 1,choose_one]

theorem policy_change (b t : Nat) :
    (Transfer 10000 (only 11) (only 12) b t ↔ 9989-t+1 ≤ 2^b) ∧
    (Transfer 10000 (only 11) (only 10) b t ↔ 10-t+1 ≤ 2^b) := by
  have left : Maximal 10000 (only 11) 11 9989 :=
    ⟨by decide,fun i lo _ => by simp [only,show i ≠ 11 by omega],fun _ => rfl,by omega⟩
  have right : Maximal 10000 (only 11) 0 10 :=
    ⟨by decide,fun i _ hi => by simp [only,show i ≠ 11 by omega],by omega,fun _ => rfl⟩
  exact ⟨edge left (by decide) (.inl rfl) _ _,edge right (by decide) (.inr rfl) _ _⟩

theorem plateau (t : Nat) :
    (Transfer 10000 (only 11) (only 12) 13 t ↔ 1798 ≤ t) ∧
    (Transfer 10000 (only 11) (only 12) 1 t ↔ 9988 ≤ t) ∧
    (Transfer 10000 (only 11) (only 12) 0 t ↔ 9989 ≤ t) := by
  rw [(policy_change _ _).1,(policy_change _ _).1,(policy_change _ _).1]
  omega

end Delegation.Grace
