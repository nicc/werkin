import Delegation.Variable
import Delegation.Minimum

/-!
If one review costs h units plus c per comparison, the robust optimal
batch size is near the square root of h/c. This is an exact discrete
result using multiplication only. It covers adaptive scheduling too.
-/
namespace Delegation.Rounds.Live

def gap (h c j : Nat) := h+c*j
def burden (h c j : Nat) := (j+1)*gap h c j

/-- Compare burdens per cut by cross multiplication. -/
def Prefer (h c a b : Nat) := b * burden h c a ≤ a * burden h c b

theorem exchange (h c a k : Nat) :
    (a+k)*burden h c a + k*(c*a*(a+k)) =
      a*burden h c (a+k) + k*h := by
  unfold burden gap
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  simp only [Nat.mul_left_comm a c]
  ac_rfl

theorem smaller {a b : Nat} (lt : a < b) (h c : Nat) :
    Prefer h c a b ↔ h ≤ c*a*b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have pos : 0 < k := by omega
  have eq := exchange h c a k
  unfold Prefer
  constructor
  · intro le
    apply Nat.le_of_mul_le_mul_left _ pos
    omega
  · intro le
    have := Nat.mul_le_mul_left k le
    omega

theorem larger {a b : Nat} (lt : a < b) (h c : Nat) :
    Prefer h c b a ↔ c*a*b ≤ h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have pos : 0 < k := by omega
  have eq := exchange h c a k
  unfold Prefer
  constructor
  · intro le
    apply Nat.le_of_mul_le_mul_left _ pos
    omega
  · intro le
    have := Nat.mul_le_mul_left k le
    omega

def BestRate (h c a : Nat) := 0 < a ∧ ∀ b, 0 < b → Prefer h c a b

/-- Checking two neighbors is necessary and sufficient for the global
minimum of real burden per cut. Ties between adjacent integers are allowed. -/
theorem square_root (h c a : Nat) :
    BestRate h c a ↔ 0 < a ∧ c*(a-1)*a ≤ h ∧ h ≤ c*a*(a+1) := by
  constructor
  · rintro ⟨pos,best⟩
    refine ⟨pos,?_,(smaller (Nat.lt_succ_self a) h c).mp (best _ (by omega))⟩
    by_cases one : a = 1
    · simp [one]
    exact (larger (by omega : a-1 < a) h c).mp (best _ (by omega))
  · rintro ⟨pos,l,u⟩
    refine ⟨pos,?_⟩
    intro b _
    rcases Nat.lt_trichotomy a b with lt|rfl|gt
    · apply (smaller lt h c).mpr
      exact Nat.le_trans u (Nat.mul_le_mul_left _ lt)
    · exact Nat.le_refl _
    · apply (larger gt h c).mpr
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) l

def testSize (h c a : Nat) : Option Unit :=
  if 0 < a ∧ h ≤ c*a*(a+1) then some () else none

def batchSize (h c : Nat) := ((Planner.least (testSize h c) (h+1)).getD (1,())).1

theorem batchSize_best (h : Nat) {c : Nat} (cost : 0 < c) :
    BestRate h c (batchSize h c) := by
  have enough : h ≤ c*(h+1)*(h+1+1) := by
    have l := Nat.le_mul_of_pos_left (h+1) cost
    have r : c*(h+1) ≤ c*(h+1)*(h+1+1) := Nat.le_mul_of_pos_right (c*(h+1)) (Nat.zero_lt_succ (h+1))
    omega
  unfold batchSize
  cases eq : Planner.least (testSize h c) (h+1) with
  | none =>
    have impossible := Planner.least_none.mp eq (h+1) (Nat.le_refl _)
    simp [testSize,enough] at impossible
  | some p =>
    obtain ⟨a,qualifies⟩ := p
    obtain ⟨_,hit,prev⟩ := Planner.least_some eq
    simp [testSize] at hit
    change BestRate h c a
    rw [square_root]
    refine ⟨hit.1,?_,hit.2⟩
    by_cases one : a = 1
    · simp [one]
    have before := prev (a-1) (by omega)
    have pos : 0 < a-1 := by omega
    simp [testSize,pos,show a-1+1=a by omega] at before
    omega

theorem best_feasible {h c a b t : Nat} (best : BestRate h c a)
    (pos : 0 < b) (ok : burden h c b ≤ b*(2*t+1)) :
    burden h c a ≤ a*(2*t+1) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans (best.2 b pos)
  rw [Nat.mul_left_comm b a]
  exact Nat.mul_le_mul_left a ok

/-- A decision procedure for the unbounded online design problem. -/
theorem synthesize_rate {c n : Nat} (cost : 0 < c) (live : 0 < n) (t h low : Nat) :
    CanTrack t (gap h c) low n ↔
      n ≤ 2*t+1 ∧ burden h c (batchSize h c) ≤ batchSize h c * (2*t+1) := by
  rw [no_mixture live]
  have best := batchSize_best h cost
  constructor
  · rintro ⟨w,b,pos,ok⟩
    exact ⟨w,best_feasible best pos ok⟩
  · rintro ⟨w,ok⟩
    exact ⟨w,_,best.1,ok⟩

/-- Example with high fixed cost. Eight comparisons in one burst are
optimal. Even unlimited history-dependent scheduling cannot achieve 39. -/
theorem batch_example (low : Nat) :
    batchSize 64 1 = 8 ∧
    CanTrack 40 (gap 64 1) low 1 ∧ ¬ CanTrack 39 (gap 64 1) low 1 ∧
    burden 64 1 1 > 1*81 ∧ burden 64 1 16 > 16*81 := by
  rw [synthesize_rate (by decide) (by decide),synthesize_rate (by decide) (by decide)]
  decide

end Delegation.Rounds.Live
