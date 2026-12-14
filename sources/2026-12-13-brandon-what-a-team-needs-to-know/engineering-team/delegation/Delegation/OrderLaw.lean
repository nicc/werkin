import Delegation.Completion
import Delegation.Lottery

/-! Weighted mixtures of serial diagnostic orders. -/
namespace Delegation.Completion
open Load Subset Lottery

abbrev Deck (X : Type) := Law (List X)

variable {X : Type} [DecidableEq X] (g : Suite X)
variable {ws xs ys : List X} {a b : Deck X} {u v w : X → Nat}

structure Meets (ws : List X) (budget : X → Nat) (l : Deck X) : Prop where
  live : 0 < size l
  valid : Good l (fun row => row.Perm ws)
  target : ∀ i, i ∈ ws → moment l (fun row => price g row i) ≤ size l * budget i

omit [DecidableEq X] in
theorem test {A : Type} {l : Law A} (live : 0 < size l)
    (cost : A → X → Nat) (bound : ∀ x, x ∈ l → Legal g ws (cost x.2))
    (targets : ∀ i, i ∈ ws → moment l (fun y => cost y i) ≤ size l * u i) :
    Legal g ws u := by
  intro xs hx
  have h : moment l (fun _ => need g xs) ≤ moment l (fun y => total xs (cost y)) :=
    Lottery.le (fun x m => bound x m xs hx)
  rw [constant,average] at h
  apply Nat.le_of_mul_le_mul_left _ live
  rw [← Sums.left]
  exact Nat.le_trans h (mono fun i mem => targets i (hx.2 mem))

theorem necessary (clean : ws.Nodup) (done : Meets g ws u a) : Legal g ws u := by
  refine test g done.live (price g) ?_ done.target
  intro x h xs sub
  have p := done.valid x h
  exact bound g (p.symm.nodup clean) ⟨sub.1,fun _ hi => p.symm.subset (sub.2 hi)⟩

theorem blend {r s : Nat} (l : Meets g ws u a) (h : Meets g ws v b)
    (pos : 0 < r+s) (comb : ∀ i, r*u i + s*v i ≤ (r+s)*w i) :
    Meets g ws w (mix r s a b) := by
  constructor
  · rw [mix_size]; exact Nat.mul_pos (Nat.mul_pos pos l.live) h.live
  · exact mix_good l.valid h.valid
  · exact fun i mem => mix_le (l.target i mem) (h.target i mem) (comb i)

def sequence (l r : Deck X) : Deck X := product l r (· ++ ·)

def delay (xs : List X) (u : X → Nat) (i : X) :=
  u i - fee g i (duration g xs)

theorem prefix_cost (l : Meets g xs u a) (i : X) (inLeft : i ∈ xs) (b : Deck X) :
    moment (sequence a b) (fun order => price g order i) =
    moment a (fun order => price g order i) * size b := by
  have h := shifted (a := a) (b := b) (join := (· ++ ·)) (f := fun order => price g order i)
    (g := fun order => price g order i) (h := fun _ => 0)
    (fun x hx y _ => by
      change price g (x.2 ++ y.2) i = price g x.2 i + 0
      rw [Nat.add_zero,price,before g ((l.valid x hx).symm.subset inLeft)]; rfl)
  rw [constant,Nat.mul_zero,Nat.mul_zero,Nat.add_zero] at h
  exact h

theorem suffix_cost (l : Meets g xs u a) (i : X) (out : i ∉ xs) (b : Deck X) :
    moment (sequence a b) (fun order => price g order i) =
    size a * fee g i (duration g xs) * size b +
    size a * moment b (fun order => price g order i) := by
  have h := shifted (a := a) (b := b) (join := (· ++ ·)) (f := fun order => price g order i)
    (g := fun _ => fee g i (duration g xs)) (h := fun order => price g order i)
    (fun x hx y _ => by
      have miss : i ∉ x.2 := fun here => out ((l.valid x hx).subset here)
      have eq : duration g x.2 = duration g xs := Sums.perm (l.valid x hx) _
      change price g (x.2 ++ y.2) i = fee g i (duration g xs) + price g y.2 i
      rw [price,later g miss,eq,fee,Nat.mul_add]; rfl)
  rw [constant] at h
  exact h

theorem serial (ok : (xs ++ ys).Perm ws) (clean : ws.Nodup)
    (l : Meets g xs u a) (r : Meets g ys (delay g xs u) b)
    (time : ∀ i, i ∈ ys → fee g i (duration g xs) ≤ u i) :
    Meets g ws u (sequence a b) := by
  constructor
  · rw [sequence,product_size]; exact Nat.mul_pos l.live r.live
  · exact product_good fun x hx y hy => ((l.valid x hx).append (r.valid y hy)).trans ok
  intro i h
  have mem := ok.symm.subset h
  rw [sequence,product_size]
  rcases List.mem_append.mp mem with first|last
  · rw [← sequence,prefix_cost g l _ first,Nat.mul_right_comm (size a) (size b)]
    exact Nat.mul_le_mul_right _ (l.target i first)
  · have absent : i ∉ xs := fun hit =>
      (List.pairwise_append.mp (ok.symm.nodup clean)).2.2 i hit i last rfl
    rw [← sequence,suffix_cost g l _ absent]
    have bound := r.target i last
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _) ?_
    have paid : fee g i (duration g xs) + delay g xs u i = u i := Nat.add_sub_of_le (time i last)
    rw [Nat.mul_right_comm (size a) _ (size b),← Nat.mul_assoc,← Nat.mul_add,paid]
    exact Nat.le_refl _

end Delegation.Completion
