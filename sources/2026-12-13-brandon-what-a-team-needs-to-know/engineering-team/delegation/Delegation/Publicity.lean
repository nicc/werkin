import Delegation.Cancellation
import Delegation.AlignedScopes

/-!
Exact minimum disclosure for arbitrary overlapping views. Through
signed cancellation the lower bound extracts an ordinary cover of
the raw flags. The reverse construction needs only one-bit reports.
-/
namespace Delegation.First
open Signed

variable {I M : Type} {s : Staff I} {p : Protocol I M} {n d c : Nat}

theorem no_blind_spot {js : List I} {g : Run → Bool}
    (mem : js ⊆ s.people) (h : Reads s js g) (live : contrastAt n g ≠ 0) :
    Covers s n js := by
  refine ⟨mem,?_⟩
  intro j l
  apply Classical.byContradiction
  intro none
  apply live
  apply cancellation l
  intro x
  symm
  apply h
  intro i m
  apply unseen
  exact Bool.eq_false_iff.mpr (fun e => none ⟨i,m,e⟩)

theorem cost_of_interaction (loc : Local s p d) (lim : Limit s p d c)
    {a : Run} (live : mass (charge n) (prefixCell s p d a (cube n)) ≠ 0) :
    ∃ js, Covers s n js ∧ minimum d js.length ≤ c := by
  obtain ⟨js,m,bound,g,h,hit⟩ := extract_senders loc lim live
  exact ⟨js,no_blind_spot m h hit,bound⟩

theorem all_clear (v : Verdict s p d n) :
    mass (charge n) (prefixCell s p d ok (cube n)) = 1 := by
  classical
  unfold prefixCell
  rw [Signed.restrict]
  apply singleton_mass
  intro x m
  rw [decide_eq_true_eq]
  constructor
  · intro eq
    have a : Clear x n := by simpa [binary,all_ok,none_iff] using (v _ _ eq).symm
    funext j
    rcases Nat.lt_or_ge j n with l|l
    · exact a j l
    · exact tail_zero m l
  · rintro rfl
    exact refl _ _ _ _

theorem general_law (s : Staff I) (n d c : Nat) (pos : 0 < d) :
    Can s n d c ↔ ∃ js, Covers s n js ∧ minimum d js.length ≤ c := by
  classical
  constructor
  · rintro ⟨_,_,loc,v,lim⟩
    exact cost_of_interaction loc lim (by rw [all_clear v]; decide)
  · rintro ⟨js,h,room⟩
    exact cover_bound h pos room

theorem marginal {d k l : Nat} (pos : 0 < d) (le : k ≤ l) :
    minimum d k + 2^(k/d) * (l-k) ≤ minimum d l := by
  obtain ⟨len,cnt,eq⟩ := sizes (k := l) pos
  have a := aggregate (k/d) (planSizes d l)
  rw [len,cnt] at a
  have b : 2^(k/d)*l = k%d*2^(k/d) + 2^(k/d)*(d*(k/d)) + 2^(k/d)*(l-k) := by
    rw [Nat.mul_comm (k%d),← Nat.mul_add,Nat.mod_add_div,← Nat.mul_add,Nat.add_sub_of_le le]
  rw [b] at a
  rw [← eq]
  unfold minimum
  omega

theorem cover_law {cs : List I} (opt : Covers s n cs)
    (least : ∀ js, Covers s n js → cs.length ≤ js.length)
    (d c : Nat) (pos : 0 < d) : Can s n d c ↔ minimum d cs.length ≤ c := by
  rw [general_law _ _ _ _ pos]
  constructor
  · rintro ⟨js,h,b⟩
    have := marginal pos (least js h)
    omega
  · exact fun b => ⟨cs,opt,b⟩

theorem at_least {d k : Nat} (hd : 0 < d) : k+1 ≤ minimum d k := by
  have a := marginal (k := 0) (l := k) hd (Nat.zero_le _)
  simp [minimum,fee] at a
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm k 1)) a

theorem long_enough {d k : Nat} (hd : 0 < d) (le : k ≤ d) : minimum d k = k+1 := by
  rcases Nat.eq_or_lt_of_le le with e | lt
  · subst k
    simp [minimum,fee,Nat.div_self hd,Nat.add_comm]
  · simp [minimum,fee,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.add_comm]

end Delegation.First
