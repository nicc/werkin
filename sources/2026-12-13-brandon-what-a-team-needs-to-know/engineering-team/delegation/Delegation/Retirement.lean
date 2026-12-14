import Delegation.Staged

/-!
Exactly when can a team dispense with any supplementary handoff?
Even a single newly requested threshold can make an entire missing
interval relevant. Only the longest relevant interval sets the wait.
-/
namespace Delegation.Grace
open Thresholds Retool

variable {p r n t k : Nat} {K L : Keys} {ks : List Nat}

theorem bare_roll (pos : 0 < r) :
    Bare (rolled t K) p r ↔ Bare K p (r+t) := by
  constructor
  · intro old i lo hi
    apply Bool.eq_false_iff.mpr
    intro hit
    have e := (spectrum K t (min i (p+r))).mpr ⟨i,by omega,by omega,hit⟩
    rw [old _ (by omega) (by omega)] at e
    contradiction
  · intro old i lo hi
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨j,a,b,h⟩ := (spectrum _ _ _).mp hit
    rw [old _ (by omega) (by omega)] at h
    contradiction

theorem no_charge :
    capacity r (offset L p) ≤ 1 ↔ Bare L p r := by
  have dormant_iff : active r (offset L p) = false ↔ Bare L p r := by
    constructor
    · intro off i lo hi
      apply Bool.eq_false_iff.mpr
      intro hit
      have h := (active_iff (n := r) (K := offset L p)).mpr
        ⟨i-p,by omega,by omega,by rw [offset,Nat.sub_add_cancel (by omega),hit]⟩
      rw [off] at h
      contradiction
    · intro empty
      apply Bool.eq_false_iff.mpr
      intro on
      obtain ⟨i,lo,hi,h⟩ := active_iff.mp on
      exact Bool.false_ne_true ((empty (i+p) (by omega) (by omega)).symm.trans h)
  rw [← dormant_iff]
  constructor
  · intro le
    apply Bool.eq_false_iff.mpr
    intro on
    cases r with
    | zero => simp [active] at on
    | succ r =>
      rw [capacity,if_pos on] at le
      have := nonzero r (offset L p)
      have := nonzero r (lower (offset L p))
      omega
  · intro off
    simp [dormant off]

def Ready (n : Nat) (K L : Keys) (t : Nat) :=
  ∀ p r, p+r ≤ n → t < r → Bare K p r → Bare L p r

theorem independent : Transfer n K L 0 t ↔ Ready n K L t := by
  rw [frontier,← exact_price,hardest]
  constructor
  · intro ok p r fits late bare
    have eq : r-t+t = r := by omega
    have old : Bare (rolled t K) p (r-t) := (bare_roll (by omega)).mpr (by rwa [eq])
    have new := no_charge.mp (ok p (r-t) (by omega) old)
    simpa only [eq] using (bare_roll (t := t) (K := L) (by omega)).mp new
  · intro ready p r fits bare
    apply no_charge.mpr
    by_cases pos : 0 < r
    · rw [bare_roll pos] at bare ⊢
      exact ready _ _ (by omega) (by omega) bare
    · intro; omega

def quiet (L : Keys) (p r : Nat) := if active r (offset L p) then r else 0

theorem quiet_iff : quiet L p r ≤ t ↔ (t < r → Bare L p r) := by
  cases e : active r (offset L p) with
  | false =>
    exact ⟨fun _ _ => no_charge.mp (by simp [dormant e]),fun _ => by simp [quiet,e]⟩
  | true =>
    have : ¬Bare L p r := by
      intro empty
      obtain ⟨i,lo,hi,h⟩ := active_iff.mp e
      exact Bool.false_ne_true ((empty (i+p) (by omega) (by omega)).symm.trans h)
    simp [quiet,e,this]

def delay (L : Keys) : Nat → List Nat → Nat
  | m,[] => quiet L 0 m
  | m,a::as => max (quiet L a (m-a)) (delay L (a-1) as)

theorem wait_time (ok : ordered n ks = true) : Ready n (listKeys ks) L t ↔ delay L n ks ≤ t := by
  induction ks generalizing n with
  | nil =>
    rw [delay,quiet_iff]
    constructor
    · exact fun ready hi => ready 0 n (by omega) hi (fun _ _ _ => rfl)
    · intro all p r fits late _ i lo hi
      exact all (by omega) i (by omega) (by omega)
  | cons k ks ih =>
    obtain ⟨lt,le,sorted⟩ := ordered_cons.mp ok
    have below {p r : Nat} (fits : p+r ≤ k-1) :
        Bare (listKeys (k::ks)) p r ↔ Bare (listKeys ks) p r := by
      constructor
      · intro bare i lo hi
        simpa [listKeys,Join,only,show i ≠ k by omega] using bare i lo hi
      · intro bare i lo hi
        simp [listKeys,Join,only,bare i lo hi,show i ≠ k by omega]
    rw [delay,Nat.max_le,quiet_iff,← ih (Gap.resize sorted (by omega : peak ks ≤ k-1))]
    constructor
    · intro ready
      constructor
      · intro high
        apply ready _ _ (by omega) high
        intro i big _
        simp [listKeys,Join,only,(top sorted).2 i (by omega),show i ≠ k by omega]
      · intro p r fits late bare
        exact ready _ _ (by omega : p+r ≤ n) late ((below fits).mpr bare)
    · rintro ⟨above,small⟩ p r fits late bare
      by_cases big : k ≤ p
      · exact fun i lo hi => above (by omega) i (by omega) (by omega)
      have limit : p+r ≤ k-1 := by
        by_cases span : k ≤ p+r
        · have h := bare k (by omega) span
          simp [listKeys,Join,only] at h
        omega
      exact small _ _ limit late ((below limit).mp bare)

end Delegation.Grace
