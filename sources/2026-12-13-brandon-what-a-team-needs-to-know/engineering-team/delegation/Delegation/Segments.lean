import Delegation.Publication
import Delegation.Color

/-!
Minimize maximum private exposure given a deadline. Assigning
consecutive segments to actors attains the lower bound. A separate
condition on the longest hole-free run works even for huge views.
-/
namespace Delegation.First

variable {I : Type} {s : Staff I} {n d r : Nat}

def Width (s : Staff I) (r : Nat) :=
  ∀ i, i ∈ s.people → ∀ k e, Has (s.view i) k e → e ≤ k+r

def Budget (s : Staff I) (r : Nat) :=
  ∀ i, i ∈ s.people → ∃ xs : List Nat, xs.length ≤ r ∧
    ∀ j, s.view i j = true → j ∈ xs

theorem width (h : Budget s r) : Width s r := by
  intro i mem k e see
  obtain ⟨xs,lim,view⟩ := h i mem
  have count : e-k ≤ (xs.map (· - k)).length := by
    apply Color.size_of_prefix
    intro j lt
    exact List.mem_map.mpr ⟨k+j,view _ (see (k+j) (by omega) (by omega)),by omega⟩
  rw [List.length_map] at count
  omega

theorem speed (h : Width s r) (n k : Nat) : reach s n k ≤ k+r := by
  apply Nat.max_le.mpr
  exact ⟨by omega,(Session.peak_iff _ _ _).mpr fun i m =>
    h i m _ _ (span_covers _ _ _)⟩

theorem throughput (h : Width s r) (n t : Nat) : through s n t ≤ t*r := by
  induction t with
  | zero => simp [through]
  | succ t ih =>
    rw [through,Nat.succ_mul]
    exact Nat.le_trans (speed h _ _) (Nat.add_le_add_right ih _)

def blocks (d r : Nat) : Staff Nat :=
  ⟨List.range d,fun i j => decide (i*r ≤ j ∧ j < i*r+r)⟩

theorem light (d r : Nat) : Budget (blocks d r) r := by
  intro i _
  refine ⟨(List.range r).map (i*r+·),by simp,?_⟩
  intro j h
  simp [blocks] at h
  exact List.mem_map.mpr ⟨j-i*r,List.mem_range.mpr (by omega),by omega⟩

theorem step_bound {i : I} (m : i ∈ s.people) {k e : Nat}
    (see : Has (s.view i) k e) (l : e ≤ n) : e ≤ reach s n k :=
  Nat.le_trans (spans l see) (dominates _ _ m _)

theorem block_rate (n d r t : Nat) (le : t ≤ d) :
    through (blocks d r) n t = min n (t*r) := by
  induction t with
  | zero => simp [through]
  | succ t ih =>
    have a := within (blocks d r) n (t+1)
    have b := throughput (width (light d r)) n (t+1)
    have c : min n ((t+1)*r) ≤ reach (blocks d r) n (through (blocks d r) n t) := by
      apply step_bound (i := t) (List.mem_range.mpr le) _ (Nat.min_le_left _ _)
      intro j l h
      rw [ih (by omega)] at l
      rw [Nat.succ_mul] at h
      exact decide_eq_true (by omega)
    exact Nat.le_antisymm (Nat.le_min.mpr ⟨a,b⟩) c

def Feasible (s : Staff I) (n d : Nat) :=
  ∃ (Z : Type) (a : Protocol I Z), Local s a d ∧ Private s a n d ∧ Solves s a n d

theorem segment_design (n d r : Nat) :
    Feasible (blocks d r) n d ↔ n ≤ d*r := by
  unfold Feasible
  rw [decide_rounds,block_rate _ _ _ _ (Nat.le_refl _)]
  omega

/-- The number of parallel workers and the message alphabet are both unrestricted. -/
theorem exposure_tradeoff (n d r : Nat) :
    (∃ (J : Type) (staff : Staff J), Budget staff r ∧ Feasible staff n d) ↔ n ≤ d*r := by
  constructor
  · rintro ⟨_,staff,budget,sol⟩
    have bound := throughput (width budget) n d
    rw [(decide_rounds _ _ _).mp sol] at bound
    exact bound
  · intro le
    exact ⟨Nat,blocks d r,light _ _,(segment_design _ _ _).mpr le⟩

end Delegation.First
