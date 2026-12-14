import Delegation.Sums

/-!
A resource account over time. Each job earns an allowance and consumes
an amount. Surplus carries forward without expiration. Every prefix must
be affordable. The reserve is the minimum initial balance.
-/
namespace Delegation.Reserve
open Load

variable {X : Type} (earn spend : X → Nat)

def required : List X → Nat
  | [] => 0
  | x::xs => spend x + required xs - earn x

def Safe (xs : List X) (b : Nat) :=
  ∀ ys, ys <+: xs → total ys spend ≤ b + total ys earn

theorem exact (xs : List X) (b : Nat) :
    Safe earn spend xs b ↔ required earn spend xs ≤ b := by
  induction xs generalizing b with
  | nil =>
    constructor
    · exact fun _ => Nat.zero_le _
    · rintro _ ys ⟨tail,eq⟩
      have e := (List.append_eq_nil_iff.mp eq).1
      subst ys
      exact Nat.zero_le _
  | cons x xs ih =>
    rw [required]
    constructor
    · intro safe
      have h := safe [x] ⟨xs,rfl⟩
      change spend x + 0 ≤ b + (earn x + 0) at h
      have tail : Safe earn spend xs (b+earn x-spend x) := by
        rintro ys ⟨zs,eq⟩
        have budget := safe (x::ys) ⟨zs,by rw [List.cons_append,eq]⟩
        change spend x + total ys spend ≤ b + (earn x + total ys earn) at budget
        omega
      have := (ih _).mp tail
      omega
    · intro h ys pre
      cases ys with
      | nil => exact Nat.zero_le _
      | cons y ys =>
        obtain ⟨zs,e⟩ := pre
        rw [List.cons_append] at e
        obtain ⟨rfl,eq⟩ := List.cons.inj e
        have budget := (ih (b+earn y-spend y)).mpr (by omega) ys ⟨zs,eq⟩
        change spend y + total ys spend ≤ b + (earn y + total ys earn)
        omega

theorem compose (xs ys : List X) :
    required earn spend (xs ++ ys) =
      max (required earn spend xs) (total xs spend + required earn spend ys - total xs earn) := by
  induction xs with
  | nil => simp [required,total]
  | cons x xs ih =>
    rw [List.cons_append,required,ih,required]
    change _ = max _ ((spend x + total xs spend) + _ - (earn x + total xs earn))
    omega

def cycles (xs : List X) : Nat → List X
  | 0 => []
  | n+1 => xs ++ cycles xs n

theorem surplus (xs : List X) (ok : total xs spend ≤ total xs earn) (n : Nat) :
    required earn spend (cycles xs (n+1)) = required earn spend xs := by
  induction n with
  | zero => simp [cycles]
  | succ n ih =>
    rw [cycles,compose,ih]; omega

theorem deficit (xs : List X) (le : total xs earn ≤ total xs spend) (n : Nat) :
    required earn spend (cycles xs (n+1)) =
      required earn spend xs + n*(total xs spend-total xs earn) := by
  induction n with
  | zero => simp [cycles]
  | succ n ih =>
    rw [cycles,compose,ih,Nat.succ_mul]; omega

theorem sustainable (xs : List X) (b : Nat) :
    (∀ n, Safe earn spend (cycles xs (n+1)) b) ↔
      total xs spend ≤ total xs earn ∧ required earn spend xs ≤ b := by
  constructor
  · intro safe
    have h := (exact _ _ _ _).mp (safe 0)
    simp [cycles] at h
    refine ⟨?_,h⟩
    apply Nat.le_of_not_gt
    intro over
    have bad := (exact _ _ _ _).mp (safe (b+1))
    rw [deficit _ _ _ (Nat.le_of_lt over)] at bad
    have low := Nat.mul_le_mul_left (b+1) (show 1 ≤ total xs spend - total xs earn by omega)
    rw [Nat.mul_one] at low
    omega
  · rintro ⟨ok,small⟩ n
    rw [exact,surplus _ _ _ ok]; exact small

end Delegation.Reserve
