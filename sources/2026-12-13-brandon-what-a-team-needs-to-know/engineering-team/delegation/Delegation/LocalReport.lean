import Delegation.Range

namespace Delegation.Interaction
open Fingerprint

/-- The sender sees the same deck and knows the all-clear count.
Subtract the smallest feasible count before encoding. -/
def send (n k : Nat) (ds : Deck (n+1)) (z : Nat) :=
  Bits.code k (z-low n ds)

def decode (n k : Nat) (ds : Deck (n+1)) (msg : Bits k) :=
  rebuild (n+1) ds (low n ds + Bits.value k msg)

theorem decodes (n k : Nat) (f : Hist (n+1)) (room : width n (publish (n+1) f) ≤ 2^k) :
    let ds := publish (n+1) f
    decode n k ds (send n k ds (f (zero (n+1)))) = f := by
  intro ds
  obtain ⟨l,h⟩ := contains n f
  unfold width at room
  have bound : f (zero (n+1)) - low n ds < 2^k := by unfold ds; omega
  rw [decode,send,Bits.value_code k bound]
  unfold ds
  rw [Nat.add_sub_of_le l,rebuild_known]

theorem possible_width (n : Nat) (f : Hist (n+1)) :
    width n (publish (n+1) f) ≤ sum (n+1) f / 2^n+1 := by
  have inside := contains n f
  have sorted := Nat.le_trans inside.1 inside.2
  obtain ⟨u,seen,top⟩ := (anchor_iff n f _).mpr ⟨sorted,Nat.le_refl _⟩
  obtain ⟨v,equal,bottom⟩ := (anchor_iff n f _).mpr ⟨Nat.le_refl _,sorted⟩
  have same : Agree (n+1) u v := published.mp ((published.mpr seen).trans (published.mpr equal).symm)
  have high := mass_bound (forced same)
  rw [offset,top,bottom,same_mass seen] at high
  unfold width
  omega

/-- Can the specified number of bits answer just this question for
every possible joint table consistent with this particular deck? -/
def Suffices {n k : Nat} (ds : Deck (n+1)) (p : Test (n+1)) (report : Hist (n+1) → Bits k) :=
  ∀ u v, publish (n+1) u = ds → publish (n+1) v = ds → report u = report v →
    tally (n+1) p u = tally (n+1) p v

theorem sufficient_test {n k : Nat} {ds : Deck (n+1)} (p : Test (n+1))
    (room : width n ds ≤ 2^k) :
    Suffices ds p (fun f => send n k ds (f (zero (n+1)))) := by
  intro u v hu hv agree
  have a := decodes n k u (by rw [hu]; exact room)
  have b := decodes n k v (by rw [hv]; exact room)
  simp only [hu,hv] at a b
  have eq : u = v := a.symm.trans ((congrArg (decode n k ds) agree).trans b)
  rw [eq]

theorem test_injective {n : Nat} {p : Test n} (matters : contrast n p ≠ 0)
    {f g : Hist n} (same : Agree n f g) (tied : tally n p f = tally n p g) : f = g := by
  have eq := response (forced same) p
  rw [tied,Int.sub_self] at eq
  have z := (Int.mul_eq_zero.mp eq.symm).resolve_right matters
  apply one_cell same (zero n)
  unfold offset at z
  omega

theorem local_lower {n k : Nat} {p : Test (n+1)} (matters : contrast (n+1) p ≠ 0)
    (f : Hist (n+1)) {report : Hist (n+1) → Bits k}
    (h : Suffices (publish (n+1) f) p report) : width n (publish (n+1) f) ≤ 2^k := by
  let ds := publish (n+1) f
  let w := width n ds
  let row := fun i : Fin w => rebuild (n+1) ds (low n ds + i.val)
  have describe (i : Fin w) :
      publish (n+1) (row i) = ds ∧ (row i) (zero (n+1)) = low n ds+i.val := by
    have hl : low n ds ≤ high n ds := Nat.le_trans (contains n f).1 (contains n f).2
    have hr : i.val < high n ds - low n ds + 1 := i.isLt
    have within : low n ds ≤ low n ds + i.val ∧ low n ds+i.val ≤ high n ds := by omega
    have claim := realized f ((range_iff n f _).mpr within)
    exact ⟨published.mpr claim.1,claim.2⟩
  let emit := fun i : Fin w => report (row i)
  have distinct : (List.finRange w).Pairwise (fun i j => emit i ≠ emit j) := by
    apply (Counting.distinct_fin w).imp
    intro i j ne eq
    obtain ⟨pi,ai⟩ := describe i
    obtain ⟨pj,aj⟩ := describe j
    have tied := h _ _ pi pj eq
    have same := test_injective matters (published.mp (pi.trans pj.symm)) tied
    rw [same] at ai
    exact ne (Fin.ext (by omega))
  have ub := Bits.injection_bound emit distinct
  rw [List.length_finRange] at ub
  exact ub

/-- For a fixed deck there are two possibilities. Either the decision
statistic costs no extra information, or it costs exactly as many bits
as full reconstruction of the missing joint histogram. -/
theorem local_dichotomy (n k : Nat) (f : Hist (n+1)) (p : Test (n+1)) :
    (∃ report : Hist (n+1) → Bits k, Suffices (publish (n+1) f) p report) ↔
       contrast (n+1) p = 0 ∨ width n (publish (n+1) f) ≤ 2^k := by
  constructor
  · rintro ⟨report,h⟩
    by_cases eq : contrast (n+1) p = 0
    · exact Or.inl eq
    · exact Or.inr (local_lower eq f h)
  · rintro (eq|room)
    · refine ⟨fun _ => zero k,?_⟩
      intro u v pu pv _
      have resp := response (forced (published.mp (pu.trans pv.symm))) p
      rw [eq,Int.mul_zero] at resp
      omega
    · exact ⟨_,sufficient_test p room⟩

end Delegation.Interaction
