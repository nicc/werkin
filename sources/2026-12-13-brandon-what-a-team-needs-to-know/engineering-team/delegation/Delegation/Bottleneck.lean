import Delegation.Index

/-!
Do the two directional costs have to be paid on the same path?
The converse here charges actual executions. No rectangular cap, linear
price, convex cost or even monotonicity of the acceptability test is needed.
-/
namespace Delegation.Bits

def fork (m : Nat) (x y : Bits (m/2)) : Bits m :=
  tab m (fun i => if i < m/2 then peek _ x i else peek _ y (i-m/2))

theorem fork_inj {m : Nat} {u v x y : Bits (m/2)}
    (same : fork m u v = fork m x y) : u = x ∧ v = y := by
  constructor
  · apply ext
    intro i hi
    have h := congrArg (fun w => peek m w i) same
    have lt : i < m := by omega
    simpa only [fork,peek_tab _ _ lt,if_pos hi] using h
  · apply ext
    intro i hi
    have h := congrArg (fun w => peek m w (i+m/2)) same
    have lt : i+m/2 < m := by omega
    simpa only [fork,peek_tab _ _ lt,if_neg (by omega : ¬ i+m/2 < m/2),
      Nat.add_sub_cancel] using h

end Delegation.Bits

namespace Delegation.Distributed
variable {W L A : Type} (w : Work W Bool L A)

def space (x : W) (p : Protocol Bool L A) :=
  2^(volume w x false p)*volume w x true p

/-- A compact one-way description when only the pathwise product
is known. A reader branch splits storage equally. An agent branch
records the actual answer and stores only the chosen continuation. -/
def compress (v : L) : Protocol Bool L A → (m : Nat) → Bits m
  | .stop _, m => Bits.tab m (fun _ => false)
  | .ask (false,_) l r, m =>
      Bits.fork m (compress v l (m/2)) (compress v r (m/2))
  | .ask (true,_) _ _, 0 => ()
  | .ask (true,f) l r, m+1 =>
      (f v, if f v then compress v r m else compress v l m)

theorem compact_suffices (x y : W) (view : w.view false x = w.view false y)
    (p : Protocol Bool L A) (m : Nat) (fits : space w x p ≤ m)
    (eq : compress (w.view true x) p m = compress (w.view true y) p m) :
    output w x p false = output w y p false := by
  induction p generalizing m with
  | stop f => simp [output,view]
  | ask q l r hl hr =>
    obtain ⟨who,f⟩ := q
    cases who
    · have pair := Bits.fork_inj (m := m) eq
      simp only [output,bit,view]
      simp only [space,volume,bit,view] at fits
      cases h : f (w.view false y) with
      | false =>
        apply hl (m/2) _ pair.1
        simp [h,Nat.pow_add,Nat.mul_assoc] at fits
        unfold space
        omega
      | true =>
        apply hr (m/2) _ pair.2
        simp [h,Nat.pow_add,Nat.mul_assoc] at fits
        unfold space
        omega
    · have payment : 0 < space w x (.ask (true,f) l r) := by
        apply Nat.mul_pos (Nat.two_pow_pos _)
        simp [volume]
        omega
      cases m with
      | zero => omega
      | succ m =>
        rw [compress,compress] at eq
        have same := Prod.mk.inj eq
        simp only [output,bit,← same.1]
        simp only [space,volume,bit] at fits
        have residual := same.2
        rw [← same.1] at residual
        cases h : f (w.view true x) with
        | false =>
          apply hl m
          · simp [h,Nat.mul_add] at fits
            have := Nat.two_pow_pos (volume w x false l)
            unfold space
            omega
          · simpa [h] using residual
        | true =>
          apply hr m
          · simp [h,Nat.mul_add] at fits
            have := Nat.two_pow_pos (volume w x false r)
            unfold space
            omega
          · simpa [h] using residual

end Delegation.Distributed

namespace Delegation.Index
open Distributed

def Accurate (n : Nat) (p : Exchange n) :=
  ∀ x, output (work n) x p false = Bits.peek n x.2 x.1.val

/-- Some *single actual execution* witnesses the entire lower bound. -/
theorem bottleneck {n : Nat} (pos : 0 < n) {p : Exchange n} (ok : Accurate n p) :
    ∃ x, n ≤ space (work n) x p := by
  apply Classical.byContradiction
  intro no
  let row := fun x : Bits n => compress (0,x) p (n-1)
  have inj : (Bits.all n).Pairwise (fun x y => row x ≠ row y) := by
    apply (Bits.distinct n).imp
    intro x y ne same
    apply ne
    apply Bits.ext
    intro i hi
    let j : Fin n := ⟨i,hi⟩
    have lt : space (work n) (j,x) p < n := Nat.lt_of_not_ge (fun ge => no ⟨_,ge⟩)
    have equal := compact_suffices (work n) (j,x) (j,y) rfl p (n-1) (by omega) same
    rw [ok,ok] at equal
    exact equal
  have lower := Bits.injection_bound row inj
  rw [Bits.size] at lower
  have := Counting.two_reflect lower
  omega

/-- A correct exchange can be replaced by a fixed question block and
a fixed answer block. The pair of volumes is copied from an actual run
of the original, so *any* uniform pathwise restriction survives. -/
theorem replace {n : Nat} (pos : 0 < n) {p : Exchange n} (ok : Accurate n p) :
    ∃ x, let b := volume (work n) x false p
         let c := volume (work n) x true p
         Accurate n (query n b c) ∧
         ∀ y i, volume (work n) y i (query n b c) = volume (work n) x i p := by
  obtain ⟨x,bound⟩ := bottleneck pos ok
  refine ⟨x,fun y => (query_reads bound y).1,?_⟩
  intro y i
  cases i
  · exact (query_volumes _ _ _ y).1
  · exact (query_volumes _ _ _ y).2

theorem any_tariff {n : Nat} (pos : 0 < n) (allowed : Nat → Nat → Prop) :
    (∃ p, Accurate n p ∧ ∀ x, allowed (volume (work n) x false p) (volume (work n) x true p)) ↔
    ∃ b c, allowed b c ∧ n ≤ 2^b*c := by
  constructor
  · rintro ⟨p,h,ok⟩
    obtain ⟨x,room⟩ := bottleneck pos h
    exact ⟨_,_,ok x,room⟩
  · rintro ⟨b,c,ok,room⟩
    refine ⟨query n b c,fun x => (query_reads room x).1,?_⟩
    intro x
    rw [(query_volumes _ _ _ x).1,(query_volumes _ _ _ x).2]
    exact ok

end Delegation.Index
