import Delegation.Conversation

/-! A signed test for whether a predicate requires all coordinates. -/
namespace Delegation.First
open Signed

def cube : Nat → List Run
  | 0 => [ok]
  | n+1 => cube n ++ (cube n).map (failAt n)

def charge : Nat → Run → Int
  | 0,_ => 1
  | n+1,x => if x n then -(charge n x) else charge n x

def contrastAt (n : Nat) (g : Run → Bool) := mass (mask (charge n) g) (cube n)

theorem append_mass {X : Type} (w : X → Int) (xs ys : List X) :
    mass w (xs ++ ys) = mass w xs + mass w ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass,ih,Int.add_assoc]

theorem swap_mass {X : Type} (w v : X → Int) (xs : List X) (f : X → X)
    (h : ∀ x, w (f x) = -v x) : mass w (xs.map f) = -mass v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass,ih,h]; omega

theorem tail_zero {n j : Nat} {x : Run} (m : x ∈ cube n) (l : n ≤ j) : x j = false := by
  induction n generalizing x with
  | zero => rw [List.mem_singleton.mp m]; rfl
  | succ n ih =>
    rcases List.mem_append.mp m with h|h
    · exact ih h (by omega)
    · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp h
      simp [failAt,show j ≠ n by omega,ih ma (by omega)]

theorem irrelevant (n j : Nat) (l : n ≤ j) (x : Run) : charge n (failAt j x) = charge n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : failAt j x n = x n := by simp [failAt,show n ≠ j by omega]
    rw [charge,charge.eq_2 x,eq,ih (by omega)]

theorem cancel_step (n : Nat) (g : Run → Bool) :
    contrastAt (n+1) g = contrastAt n g - contrastAt n (fun x => g (failAt n x)) := by
  unfold contrastAt
  rw [cube,append_mass,Int.sub_eq_add_neg]
  congr 1
  · apply Signed.congr
    intro x m
    simp [mask,charge,tail_zero m (Nat.le_refl _)]
  · apply swap_mass
    intro x
    have a : failAt n x n = true := by simp [failAt]
    cases h : g (failAt n x) <;> simp [mask,charge,irrelevant n n (Nat.le_refl _),a,h]

theorem commute (i j : Nat) (x : Run) : failAt i (failAt j x) = failAt j (failAt i x) := by
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> simp [failAt,a,b] <;> simp_all

theorem cancellation {i n : Nat} (lt : i < n) {g : Run → Bool}
    (ignored : ∀ x, g (failAt i x) = g x) : contrastAt n g = 0 := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    rw [cancel_step]
    by_cases e : i = n
    · subst n
      simp [ignored]
    · rw [ih (by omega) ignored,ih (by omega)]
      · rfl
      · intro x
        rw [commute,ignored]

theorem singleton_mass {n : Nat} {g : Run → Bool}
    (alone : ∀ x, x ∈ cube n → (g x = true ↔ x = ok)) : contrastAt n g = 1 := by
  induction n with
  | zero =>
    have a := (alone _ List.mem_cons_self).mpr rfl
    simp [contrastAt,cube,mass,mask,a,charge]
  | succ n ih =>
    rw [cancel_step,ih (fun x m => alone _ (List.mem_append.mpr (.inl m)))]
    have h : contrastAt n (fun x => g (failAt n x)) = 0 := by
      apply Signed.zero
      intro x m
      have ne : failAt n x ≠ ok := by
        intro e
        have u := congrFun e n
        simp [failAt,ok] at u
      have a := alone _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,m,rfl⟩)))
      simp [mask,a,ne]
    rw [h]
    rfl

end Delegation.First
