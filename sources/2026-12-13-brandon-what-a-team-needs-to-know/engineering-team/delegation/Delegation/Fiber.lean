import Delegation.Interaction

/-!
The hidden degree of freedom is not only an upper bound. A common set
of marginal reports can be compatible with a whole interval of integer
choices. Construct this worst case for every dimension and sample count.
-/
namespace Delegation.Interaction
open Fingerprint

def alternate : (n : Nat) → Nat → Nat → Hist n
  | 0, a, _, _ => a
  | n+1, a, b, (false,x) => alternate n a b x
  | n+1, a, b, (true,x) => alternate n b a x

def padding : (n : Nat) → Nat → Hist n
  | 0, r, _ => r
  | n+1, r, (false,x) => padding n r x
  | _+1, _, (true,_) => 0

theorem padding_size (n r : Nat) : sum n (padding n r) = r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum n (padding n r) + sum n (fun _ => 0) = r
    rw [ih,sum_const,Nat.mul_zero,Nat.add_zero]

theorem alternate_size (n a b : Nat) : sum (n+1) (alternate (n+1) a b) = 2^n * (a+b) := by
  have pair : ∀ d u v, sum d (alternate d u v) + sum d (alternate d v u) = 2^d * (u+v) := by
    intro d
    induction d with
    | zero => intro u v; change u+v = 1*(u+v); omega
    | succ d ih =>
      intro u v
      change (sum d (alternate d u v) + sum d (alternate d v u)) +
        (sum d (alternate d v u) + sum d (alternate d u v)) = _
      rw [ih,ih,Nat.add_comm v u,Nat.pow_succ',Nat.mul_assoc]
      omega
  exact pair n a b

theorem alternate_offset {a b c d : Nat} (same : a+b = c+d) (n : Nat) :
    Alternating n (alternate n a b) (alternate n c d) ((a : Int)-c) := by
  induction n generalizing a b c d with
  | zero => intro _; rfl
  | succ n ih =>
    intro x
    change Bool × Bits n at x
    rcases x with ⟨v,y⟩
    cases v
    · exact ih same y
    · have sub := ih (a := b) (b := a) (c := d) (d := c) (by omega) y
      rw [show (b : Int) - d = -((a : Int)-c) by omega,alt_neg] at sub
      exact sub

/-- n+1 Boolean flags, H requests, coordinate i for the hidden contrast.
Use 0 ≤ i ≤ H/2^n. -/
def fiber (n H i : Nat) : Hist (n+1) :=
  fun x => alternate (n+1) i (H/2^n-i) x + padding (n+1) (H%2^n) x

theorem fiber_size {n H i : Nat} (le : i ≤ H/2^n) : sum (n+1) (fiber n H i) = H := by
  unfold fiber
  rw [sum_add,padding_size,alternate_size,Nat.add_sub_of_le le,Nat.div_add_mod]

theorem fiber_diff {n H i j : Nat} (l : i ≤ H/2^n) (r : j ≤ H/2^n) :
    Alternating (n+1) (fiber n H i) (fiber n H j) ((i : Int)-j) := by
  intro x
  have eq := alternate_offset (a := i) (b := H/2^n-i) (c := j) (d := H/2^n-j)
    (by omega) (n+1) x
  unfold fiber
  omega

theorem alt_origin (n : Nat) (d : Int) : alt n (zero n) d = d := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem fiber_injective {n H i j : Nat} (l : i ≤ H/2^n) (r : j ≤ H/2^n)
    (same : fiber n H i = fiber n H j) : i = j := by
  have diff := fiber_diff l r (zero (n+1))
  rw [same,alt_origin] at diff
  omega

/-- In a short window all the joint information is already present in
the codimension-one views. In a long one a counterexample exists. -/
theorem reconstruct_iff (n H : Nat) :
    (∀ f g : Hist (n+1), sum (n+1) f = H → Agree (n+1) f g → f = g) ↔ H < 2^n := by
  constructor
  · intro reconstruct
    apply Nat.lt_of_not_ge
    intro long
    have hi : 1 ≤ H/2^n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega)
    have lo : 0 ≤ H/2^n := Nat.zero_le _
    have eq := reconstruct _ _ (fiber_size lo) (invisible (fiber_diff lo hi))
    have := fiber_injective lo hi eq
    omega
  · intro short f g size same
    have bound := mass_bound (forced same)
    rw [size,Nat.div_eq_of_lt short] at bound
    unfold offset at bound
    apply one_cell same (zero _)
    omega

end Delegation.Interaction
