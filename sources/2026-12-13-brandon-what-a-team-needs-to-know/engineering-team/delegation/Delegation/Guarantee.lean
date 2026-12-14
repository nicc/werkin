import Delegation.Detection

/-!
Condition on a fixed set of failed checks, then draw a private seed.
The target for every present failure holds in expectation over that
seed. Correctness and an optional hard cap hold seed by seed.
-/
namespace Delegation.Lottery

variable {X Y : Type}

def transform (l : Law X) (h : X → Y) : Law Y := l.map (fun r => (r.1,h r.2))

theorem transformed (l : Law X) (h : X → Y) (f : Y → Nat) :
    moment (transform l h) f = moment l (fun x => f (h x)) := by
  simp [transform,moment,Load.total,List.map_map,Function.comp_def]

theorem transform_size (l : Law X) (h : X → Y) : size (transform l h) = size l :=
  transformed l h (fun _ => 1)

end Delegation.Lottery

namespace Delegation.Detection
open Completion Lottery Subset Load

variable {X : Type} (g : Suite X)
variable {ws : List X} {h : X → Nat} {l : Law (Policy X)} {d : Deck X}

def budget (h : X → Nat) (i : X) := 2 * g.time i * h i

structure Fair (ws : List X) (h : X → Nat) (l : Law (Policy X)) : Prop where
  live : 0 < size l
  valid : Good l (Correct ws)
  timely : ∀ i, i ∈ ws → ∀ w : X → Bool, w i = true →
    g.scale * moment l (elapsed g w) ≤ size l * h i

def Deadline (l : Law (Policy X)) (t : Nat) :=
  Good l (fun p => ∀ w, elapsed g w p ≤ t)

theorem price_law {A : Type} (l : Law A) (f : A → Nat) (i : X) :
    moment l (fun v => fee g i (f v)) = 2*g.time i*(g.scale * moment l f) := by
  rw [show (fun v => fee g i (f v)) = (fun v => 2*g.scale*g.time i*f v) from rfl,
    Lottery.left]
  ac_rfl

theorem bound_factor {A : Type} (l : Law A) (f : A → Nat) (h : X → Nat) (i : X)
    (pos : 0 < g.time i) :
    moment l (fun v => fee g i (f v)) ≤ size l * budget g h i ↔
      g.scale * moment l f ≤ size l * h i := by
  rw [price_law,budget,Nat.mul_left_comm (size l) (2*g.time i)]
  exact ⟨fun ok => Nat.le_of_mul_le_mul_left ok (by omega : 0 < 2*g.time i),
    fun ok => Nat.mul_le_mul_left _ ok⟩

variable [DecidableEq X]

theorem paid (valid : Correct ws p) :
    Legal g ws (fun i => fee g i (elapsed g (only i) p)) := by
  intro xs part
  have includes : xs ⊆ spine p := fun _ mem => demands valid (part.2 mem)
  exact Nat.le_trans (covered g part.1 includes)
    (mono (fun i _ => Nat.mul_le_mul_left _ (necessary _ _ _)))

theorem required (works : Fair g ws h l) : Legal g ws (budget g h) := by
  refine test g works.live (fun p i => fee g i (elapsed g (only i) p))
    (fun x mem => paid _ (works.valid _ mem)) ?_
  intro i mem
  have time := works.timely i mem (only i) (by simp [only])
  rw [price_law,budget]
  exact Nat.le_trans (Nat.mul_le_mul_left _ time) (Nat.le_of_eq (by ac_rfl))

theorem ordered (positive : ∀ i, i ∈ ws → 0 < g.time i)
    (good : Meets g ws (budget g h) d) :
    Fair g ws h (transform d plan) ∧ Deadline g (transform d plan) (duration g ws) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [transform_size]; exact good.live
  · intro x mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    intro w
    have eq : r.2.any w = ws.any w := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,(good.valid r hr).mem_iff]
    exact (right r.2 w).trans eq
  · intro i mem w hit
    rw [transformed,transform_size]
    apply (bound_factor _ _ _ _ i (positive i mem)).mp
    exact Nat.le_trans (Lottery.le (fun x _ =>
      Nat.mul_le_mul_left _ (faster g x.2 hit))) (good.target i mem)
  · intro x mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    intro w
    exact Nat.le_trans (within g r.2 w) (Nat.le_of_eq (Sums.perm (good.valid r hr) _))

theorem characterize (clean : ws.Nodup) (positive : ∀ i, i ∈ ws → 0 < g.time i) (h : X → Nat) :
    (∃ l, Fair g ws h l) ↔ Legal g ws (budget g h) := by
  constructor
  · exact fun ⟨_,ok⟩ => required _ ok
  · intro ok
    exact ⟨_,(ordered _ positive (realizes _ (Nat.le_refl _) clean ok)).1⟩

theorem both (clean : ws.Nodup) (positive : ∀ i, i ∈ ws → 0 < g.time i)
    (h : X → Nat) (t : Nat) :
    (∃ l, Fair g ws h l ∧ Deadline g l t) ↔
      Legal g ws (budget g h) ∧ duration g ws ≤ t := by
  constructor
  · rintro ⟨l,fair,cap⟩
    have nonempty : l ≠ [] := by
      rintro rfl
      exact Nat.not_lt_zero _ fair.live
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨required _ fair,Nat.le_trans (hard_limit _ clean (fair.valid x hx)) (cap x hx _)⟩
  · rintro ⟨ok,enough⟩
    have ⟨fair,cap⟩ := ordered _ positive (realizes _ (Nat.le_refl _) clean ok)
    exact ⟨_,fair,fun x hx w => Nat.le_trans (cap x hx w) enough⟩

end Delegation.Detection
