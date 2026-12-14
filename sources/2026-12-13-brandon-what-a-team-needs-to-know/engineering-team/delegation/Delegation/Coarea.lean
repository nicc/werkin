import Delegation.UpgradeCells

/-! Exact threshold rounding for a shared binary verdict. A fractional
plan assigns a level to each possible case on the grid 0,...,d. Pay for
the spread inside each observer's cell. No fractional plan can beat the
best deterministic one. -/
namespace Delegation.CommonDecision
open Load Sums

variable {X I : Type} {d k : Nat} {j : Job X I}

structure Levels (j : Job X I) (d : Nat) where
  value : X → Nat
  lo : I → Nat
  hi : I → Nat
  bounded : ∀ x, value x ≤ d
  yes : ∀ x, j.need x → value x = d
  no : ∀ x, j.forbid x → value x = 0
  box : ∀ e, e ∈ j.edges → lo e ≤ hi e ∧ hi e ≤ d
  inside : ∀ e, e ∈ j.edges → ∀ x, x ∈ j.cell e → lo e ≤ value x ∧ value x ≤ hi e
  fixed : ∀ e, e ∈ j.edges → j.editable e = false → lo e = hi e

def rent (s : Levels j d) := total j.edges fun e => j.fee e * (s.hi e - s.lo e)
def slice (s : Levels j d) (t : Nat) (x : X) := decide (t < s.value x)

theorem between (s : Levels j d) (t : Nat) (e : I) (m : e ∈ j.edges)
    (h : mixed j (slice s t) e = true) : s.lo e ≤ t ∧ t < s.hi e := by
  obtain ⟨x,a,y,b,ne⟩ := (mixed_iff _ _ _).mp h
  have l := s.inside _ m _ a
  have r := s.inside _ m _ b
  unfold slice at ne
  by_cases u : t < s.value x <;> by_cases v : t < s.value y <;> simp [u,v] at ne <;> omega

theorem admits (s : Levels j d) {t : Nat} (l : t < d) : Allowed j (slice s t) := by
  refine ⟨⟨fun x a => by simp [slice,s.yes _ a,l],fun x a => by simp [slice,s.no _ a]⟩,?_⟩
  intro e m split
  have a := between s t e m split
  cases h : j.editable e
  · have := s.fixed _ m h
    omega
  · rfl

theorem length (l h n : Nat) :
    total (List.range n) (fun t => if l ≤ t ∧ t < h then 1 else 0) = min n h - l := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.range_succ,Sums.append,ih]
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    split <;> omega

theorem cost_bound (s : Levels j d) :
    total (List.range d) (fun t => bill j (slice s t)) ≤ rent s := by
  unfold bill spend rent
  rw [Sums.pair_sum]
  apply Load.mono
  intro e m
  have hi := (s.box _ m).2
  have bound : total (List.range d)
      (fun t => j.fee e * (if s.lo e ≤ t ∧ t < s.hi e then 1 else 0)) =
      j.fee e * (s.hi e - s.lo e) := by
    rw [Sums.left,length,Nat.min_eq_right hi]
  rw [← bound]
  apply Load.mono
  intro t _
  split
  · rename_i h
    simp [between s t e m h]
  · exact Nat.zero_le _

theorem rounding (s : Levels j d) (pos : 0 < d) :
    ∃ t, t < d ∧ Allowed j (slice s t) ∧ d * bill j (slice s t) ≤ rent s := by
  apply Classical.byContradiction
  intro bad
  have a : total (List.range d) (fun _ => rent s + 1) ≤
      total (List.range d) (fun t => d * bill j (slice s t)) := by
    apply Load.mono
    intro t h
    have l := List.mem_range.mp h
    exact Nat.lt_of_not_ge fun e => bad ⟨t,l,admits s l,e⟩
  rw [Sums.constant,List.length_range,Nat.mul_succ,Sums.left] at a
  have b := Nat.mul_le_mul_left d (cost_bound s)
  omega

end Delegation.CommonDecision
