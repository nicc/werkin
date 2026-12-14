import Delegation.Grace

/-!
Turn the delayed migration problem into an immediate one on a smaller
window. The old and new threshold sets each widen on their lower side.
-/
namespace Delegation.Grace
open Thresholds Gap

def Transfer (n : Nat) (K L : Keys) (b t : Nat) :=
  ∃ (send : Bits n → Bits b) (read : Nat → Bits b → List Bool → Nat),
    ∀ x es, t ≤ es.length → read (code n K x) (send x) es = code n L (after n x es)

def Separates (n : Nat) (K L : Keys) (b t : Nat) (send : Bits n → Bits b) :=
  ∀ x y, SameFor n K x y → send x = send y → Later n L t x y

variable {n b t : Nat} {K L : Keys}

theorem criterion : Transfer n K L b t ↔ ∃ send, Separates n K L b t send := by
  constructor
  · rintro ⟨send,read,ok⟩
    refine ⟨send,?_⟩
    intro x y same msg es wait
    apply same_code.mp
    rw [← ok _ _ wait,← ok y _ wait,same_code.mpr same,msg]
  · rintro ⟨send,ok⟩
    let write := fun x => (code n K x,send x)
    letI : Nonempty (Bits n) := ⟨Rolling.fill n false⟩
    obtain ⟨pick,same⟩ := Memory.retract write
    refine ⟨send,fun old msg es => code n L (after n (pick (old,msg)) es),?_⟩
    intro x es wait
    obtain ⟨left,right⟩ := Prod.mk.inj (same x)
    exact same_code.mpr (ok _ x (same_code.mp left) right es wait)

theorem immediate : Transfer n K L b 0 ↔ Retool.Upgrade n K L b := by
  constructor
  · rintro ⟨send,read,ok⟩
    exact ⟨send,fun v w => read v w [],fun x => ok x [] (by decide)⟩
  · rintro ⟨send,read,ok⟩
    apply criterion.mpr
    refine ⟨send,?_⟩
    intro x y same msg
    apply now.mpr
    apply same_code.mp
    rw [← ok,← ok y,same_code.mpr same,msg]

theorem reduction :
    Transfer (n+1) K L b (t+1) ↔ Transfer n (widen K) (widen L) b t := by
  rw [criterion,criterion]
  constructor
  · rintro ⟨send,ok⟩
    refine ⟨fun x => send (pad n x false),?_⟩
    intro x y same msg
    have eq := step.mp (ok _ _ (padded same false) msg)
    rwa [inverse,inverse] at eq
  · rintro ⟨send,ok⟩
    exact ⟨fun x => send (peel n x),fun _ _ same msg => step.mpr (ok _ _ (reduces same) msg)⟩

theorem empty (K L : Keys) (b t : Nat) : Transfer 0 K L b t := by
  exact ⟨fun _ => Rolling.fill b false,fun _ _ _ => 0,fun _ _ _ => rfl⟩

def rolled : Nat → Keys → Keys
  | 0,K => K
  | t+1,K => rolled t (widen K)

theorem frontier (n : Nat) (K L : Keys) (b t : Nat) :
    Transfer n K L b t ↔ digits (Retool.width (n-t) (rolled t K) (rolled t L)) ≤ b := by
  induction t generalizing n K L with
  | zero => rw [immediate,Retool.exact_price]; rfl
  | succ t ih =>
    cases n with
    | zero =>
      rw [Nat.zero_sub,Retool.width,digits_iff]
      exact ⟨fun _ => Nat.one_le_two_pow,fun _ => empty _ _ _ _⟩
    | succ n => rw [reduction,ih,Nat.succ_sub_succ,rolled,rolled]

theorem spectrum (K : Keys) (t i : Nat) :
    rolled t K i = true ↔ ∃ j, i ≤ j ∧ j ≤ i+t ∧ K j = true := by
  induction t generalizing K with
  | zero =>
    constructor
    · exact fun h => ⟨i,Nat.le_refl _,Nat.le_refl _,h⟩
    · rintro ⟨j,lo,hi,h⟩
      rwa [show i=j by omega]
  | succ t ih =>
    rw [rolled,ih]
    constructor
    · rintro ⟨j,lo,hi,h⟩
      rcases Bool.or_eq_true_iff.mp h with k|k
      · exact ⟨j,lo,by omega,k⟩
      · exact ⟨j+1,by omega,by omega,k⟩
    · rintro ⟨j,lo,hi,h⟩
      by_cases le : j ≤ i+t
      · exact ⟨j,lo,le,by simp [widen,Join,h]⟩
      · exact ⟨i+t,by omega,by omega,by simp [widen,Join,lower,show i+t+1 = j by omega,h]⟩

theorem recover_one (ok : Transfer n K L b 1) : Transfer n K L (b+1) 0 := by
  cases n with
  | zero => exact empty _ _ _ _
  | succ n =>
    obtain ⟨send,good⟩ := criterion.mp (reduction.mp ok)
    apply criterion.mpr
    have last : ∀ m (x : Bits (m+1)), ∃ c, pad m (peel m x) c = x := by
      intro m
      induction m with
      | zero =>
        rintro ⟨v,u⟩
        exact ⟨v,rfl⟩
      | succ m ih =>
        rintro ⟨a,x⟩
        obtain ⟨c,h⟩ := ih x
        exact ⟨c,by rw [peel,pad,h]⟩
    let tail := fun x => Classical.choose (last n x)
    refine ⟨fun x => (tail x,send (peel n x)),?_⟩
    intro x y same msg
    apply now.mpr
    obtain ⟨endEq,sendEq⟩ := Prod.mk.inj msg
    have agreement := now.mp (good _ _ (reduces same) sendEq)
    have pair := padded agreement (tail x)
    have hx : pad n (peel n x) (tail x) = x := Classical.choose_spec (last n x)
    have hy : pad n (peel n y) (tail y) = y := Classical.choose_spec (last n y)
    rw [hx,endEq,hy] at pair
    exact pair

/-- Every extra arrival can save at most one supplemental bit. -/
theorem one_bit (ok : Transfer n K L b (t+1)) : Transfer n K L (b+1) t := by
  induction t generalizing n K L with
  | zero => exact recover_one ok
  | succ t ih =>
    cases n with
    | zero => exact empty _ _ _ _
    | succ n => exact reduction.mpr (ih (reduction.mp ok))

theorem cheaper (ok : Transfer n K L b t) : Transfer n K L b (t+1) := by
  obtain ⟨send,read,yes⟩ := ok
  exact ⟨send,read,fun x es le => yes x es (by omega)⟩

end Delegation.Grace
