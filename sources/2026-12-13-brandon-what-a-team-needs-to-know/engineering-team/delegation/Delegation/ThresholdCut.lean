import Delegation.Mixed
import Delegation.Session

/-!
A separation oracle using a linear number of threshold sets. For a
given comparison set with total duration P, linearly penalize each
check by twice P times its duration, in addition to the diagonal term.
Keep every profitable free check, respecting forced inclusions and
exclusions. The square (P-Q)^2 certifies that the new group of total
duration Q has no larger slack.
-/
namespace Delegation.Completion
open Load Subset

structure Mask (X : Type) where
  must : X → Bool
  skip : X → Bool

variable {X : Type} [DecidableEq X] (g : Suite X) (v : Mask X)
variable {ws xs : List X} {u : X → Nat} {i j : X}

def Eligible (ws xs : List X) :=
  Part xs ws ∧ ∀ a, a ∈ ws → (v.must a → a ∈ xs) ∧ (v.skip a → a ∉ xs)

def diagonal (i : X) := g.scale * (g.time i * g.time i)
def support (p : Nat) (i : X) := diagonal g i + fee g i p

def accept (u : X → Nat) (p : Nat) (a : X) :=
  v.must a || (!v.skip a && decide (u a ≤ support g p a))

def group (ws : List X) (u : X → Nat) (p : Nat) :=
  ws.filter (accept g v u p)

omit [DecidableEq X] in
theorem contains (u : X → Nat) (p : Nat) (a : X) :
    a ∈ group g v ws u p ↔
      a ∈ ws ∧ (v.must a ∨ (v.skip a = false ∧ u a ≤ support g p a)) := by
  simp [group,accept]

omit [DecidableEq X] in
theorem allowed (ok : ws.Nodup) (consistent : ∀ a, a ∈ ws → v.must a → v.skip a = false)
    (u : X → Nat) (p : Nat) : Eligible v ws (group g v ws u p) := by
  refine ⟨⟨List.filter_sublist.nodup ok,List.filter_sublist.subset⟩,?_⟩
  intro a h
  rw [contains]
  constructor
  · exact fun yes => ⟨h,.inl yes⟩
  · intro bad mem
    rcases mem.2 with inc|exc
    · have := consistent a h inc
      simp [this] at bad
    · simp [exc.1] at bad

def gated (xs : List X) (f : X → Nat) (a : X) := if a ∈ xs then f a else 0

theorem gated_sum (ok : ws.Nodup) (part : Part xs ws) (f : X → Nat) :
    total ws (gated xs f) = total xs f := by
  rw [split_cost ok part]
  have a : total xs (gated xs f) = total xs f := Sums.congr (fun i h => if_pos h)
  have b : total (rest ws xs) (gated xs f) = total (rest ws xs) (fun _ => 0) :=
    Sums.congr (fun _ h => if_neg (outside.mp h).2)
  rw [a,b,Sums.constant,Nat.mul_zero,Nat.add_zero]

theorem line (ok : ws.Nodup) (h : Eligible v ws xs) (u : X → Nat) (p : Nat) :
    total (group g v ws u p) u + total xs (support g p) ≤
      total xs u + total (group g v ws u p) (support g p) := by
  let ys := group g v ws u p
  have part : Part ys ws := ⟨List.filter_sublist.nodup ok,List.filter_sublist.subset⟩
  rw [← gated_sum ok part,← gated_sum ok h.1,← gated_sum ok h.1,← gated_sum ok part,
      ← Sums.add,← Sums.add]
  apply mono
  intro a ha
  have rule := h.2 a ha
  have eq : a ∈ ys ↔ v.must a ∨ v.skip a = false ∧ u a ≤ support g p a :=
    (contains g v u p a).trans (and_iff_right ha)
  by_cases old : a ∈ xs <;> by_cases new : a ∈ ys
  · simp [gated,old,new,Nat.add_comm]
  · have can : v.skip a = false := Bool.eq_false_iff.mpr (fun y => rule.2 y old)
    have miss : ¬ u a ≤ support g p a := fun le => new (eq.mpr (.inr ⟨can,le⟩))
    simp [gated,old,new]; omega
  · have le := ((eq.mp new).resolve_left (fun inc => old (rule.1 inc))).2
    simp [gated,old,new,le]
  · simp [gated,old,new]

omit [DecidableEq X] in
theorem tangent (a b : Nat) : 2*a*b ≤ a*a + b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.mul_comm k a]; omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.mul_comm k b]; omega

omit [DecidableEq X] in
theorem majorize (xs : List X) (p : Nat) :
    total xs (support g p) ≤ need g xs + g.scale * (p*p) := by
  have eq : total xs (support g p) =
      g.scale * squares g xs + 2*g.scale*duration g xs*p := by
    unfold support diagonal squares fee duration
    rw [Sums.add,Sums.left,Sums.right,Sums.left]
  rw [eq,need,Nat.mul_add]
  have h := Nat.mul_le_mul_left g.scale (tangent (duration g xs) p)
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm g.scale 2] at h
  omega

omit [DecidableEq X] in
theorem contact (xs : List X) :
    total xs (support g (duration g xs)) =
    need g xs + g.scale * (duration g xs * duration g xs) := by
  unfold support diagonal fee need
  rw [Sums.add,Sums.left,Sums.right,Sums.left]
  unfold duration squares
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.two_mul,Nat.add_mul]
  ac_rfl

theorem improve (ok : ws.Nodup) (h : Eligible v ws xs) (u : X → Nat) :
    let ys := group g v ws u (duration g xs)
    total ys u + need g xs ≤ total xs u + need g ys := by
  let p := duration g xs
  let ys := group g v ws u p
  have eq : total ys u + total xs (support g (duration g xs)) ≤
      total xs u + total ys (support g p) := line g v ok h u p
  rw [contact] at eq
  have le := majorize g ys p
  change _ + _ ≤ _ + _
  dsimp only [p,ys] at *
  omega

end Delegation.Completion
