import Delegation.Sums

/-!
Finite randomized policies represented by nonnegative integer weights.
All expectation bounds are cross-multiplied. We allow repeated outcomes
and require each listed outcome to satisfy hard constraints.
-/
namespace Delegation.Lottery
open Load

abbrev Law (X : Type) := List (Nat × X)
variable {X Y Z : Type} {a : Law X} {b : Law Y}

def moment (a : Law X) (f : X → Nat) := total a (fun x => x.1 * f x.2)
def size (a : Law X) := moment a (fun _ => 1)
def Good (a : Law X) (p : X → Prop) := ∀ x, x ∈ a → p x.2

def point (x : X) : Law X := [(1,x)]

theorem at_point (x : X) (f : X → Nat) : moment (point x) f = f x := by
  simp [moment,point,total]

theorem point_size (x : X) : size (point x) = 1 := at_point x _

theorem point_good {p : X → Prop} {x : X} (ok : p x) : Good (point x) p := by
  intro r h
  have e := List.mem_singleton.mp h
  exact e.symm ▸ ok

theorem eq {f g : X → Nat} (ok : ∀ x, x ∈ a → f x.2 = g x.2) :
    moment a f = moment a g := Sums.congr (fun x h => congrArg (x.1 * ·) (ok _ h))

theorem le {f g : X → Nat} (ok : ∀ x, x ∈ a → f x.2 ≤ g x.2) :
    moment a f ≤ moment a g := mono (fun x h => Nat.mul_le_mul_left x.1 (ok _ h))

theorem right (a : Law X) (f : X → Nat) (r : Nat) :
    moment a (fun x => f x * r) = moment a f * r := by
  unfold moment
  rw [← Sums.right]
  exact Sums.congr (fun _ _ => (Nat.mul_assoc _ _ _).symm)

theorem left (a : Law X) (r : Nat) (f : X → Nat) :
    moment a (fun x => r * f x) = r * moment a f := by
  rw [Nat.mul_comm r (moment a f),← right]
  exact eq (fun _ _ => Nat.mul_comm _ _)

theorem constant (a : Law X) (n : Nat) : moment a (fun _ => n) = size a * n := by
  simpa only [Nat.one_mul] using right a (fun _ => 1) n

theorem add (a : Law X) (f g : X → Nat) :
    moment a (fun x => f x + g x) = moment a f + moment a g := by
  unfold moment
  rw [← Sums.add]
  exact Sums.congr (fun _ _ => Nat.mul_add _ _ _)

theorem average (a : Law X) (ys : List Y) (f : X → Y → Nat) :
    moment a (fun x => total ys (f x)) = total ys (fun y => moment a (fun x => f x y)) := by
  unfold moment
  rw [Sums.pair_sum ys a (fun y x => x.1 * f x.2 y)]
  exact Sums.congr (fun _ _ => (Sums.left _ _ _).symm)

def times (r : Nat) (a : Law X) : Law X := a.map fun x => (r*x.1,x.2)

theorem scaled (r : Nat) (a : Law X) (f : X → Nat) :
    moment (times r a) f = r * moment a f := by
  unfold moment
  rw [← Sums.left,times]
  simp [total,List.map_map,Function.comp_def,Nat.mul_assoc]

def mix (r s : Nat) (a b : Law X) := times (r*size b) a ++ times (s*size a) b

theorem mixture (r s : Nat) (a b : Law X) (f : X → Nat) :
    moment (mix r s a b) f =
      r * size b * moment a f + s * size a * moment b f := by
  have split (u v : Law X) : moment (u ++ v) f = moment u f + moment v f :=
    Sums.append _ _ _
  rw [mix,split,scaled,scaled]

theorem mix_size (r s : Nat) (a b : Law X) :
    size (mix r s a b) = (r+s) * size a * size b := by
  rw [size,mixture]
  change r * size b * size a + s * size a * size b = _
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm r]

theorem mix_good {p : X → Prop} {a b : Law X} {r s : Nat}
    (ha : Good a p) (hb : Good b p) : Good (mix r s a b) p := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
    exact ha u m
  · obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
    exact hb u m

theorem mix_le {a b : Law X} {r s u v w : Nat} {f : X → Nat}
    (ha : moment a f ≤ size a * u) (hb : moment b f ≤ size b * v)
    (ok : r*u + s*v ≤ (r+s)*w) :
    moment (mix r s a b) f ≤ size (mix r s a b) * w := by
  rw [mixture,mix_size]
  refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)) ?_
  calc
    _ = size a * size b * (r*u + s*v) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ size a * size b * ((r+s)*w) := Nat.mul_le_mul_left _ ok
    _ = _ := by ac_rfl

def product (a : Law X) (b : Law Y) (join : X → Y → Z) : Law Z :=
  a.flatMap fun x => b.map (fun y => (x.1*y.1,join x.2 y.2))

theorem paired (a : Law X) (b : Law Y) (join : X → Y → Z) (f : Z → Nat) :
    moment (product a b join) f = moment a (fun x => moment b (fun y => f (join x y))) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have emit : product (x::a) b join =
        b.map (fun y => (x.1*y.1,join x.2 y.2)) ++ product a b join := rfl
    rw [emit]
    have split (u v : Law Z) : moment (u ++ v) f = moment u f + moment v f :=
      Sums.append _ _ _
    rw [split,ih]
    change _ + _ = x.1 * moment b (fun y => f (join x.2 y)) + _
    congr 1
    unfold moment
    rw [← Sums.left]
    simp [total,List.map_map,Function.comp_def,Nat.mul_assoc]

theorem product_size (a : Law X) (b : Law Y) (join : X → Y → Z) :
    size (product a b join) = size a * size b := by
  rw [size,paired]
  exact constant a (size b)

theorem product_good {p : Z → Prop} {join : X → Y → Z}
    (h : ∀ x, x ∈ a → ∀ y, y ∈ b → p (join x.2 y.2)) :
    Good (product a b join) p := by
  intro z mem
  obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact h x hx y hy

theorem shifted {join : X → Y → Z} {f : Z → Nat} {g : X → Nat} {h : Y → Nat}
    (rule : ∀ x, x ∈ a → ∀ y, y ∈ b → f (join x.2 y.2) = g x.2 + h y.2) :
    moment (product a b join) f = moment a g * size b + size a * moment b h := by
  rw [paired]
  have each (x) (mem : x ∈ a) : moment b (fun y => f (join x.2 y)) =
      g x.2 * size b + moment b h := by
    rw [eq (g := fun y => g x.2 + h y) (rule x mem),add,constant,Nat.mul_comm]
  rw [eq (g := fun x => g x * size b + moment b h) each,add,right,constant]

end Delegation.Lottery
