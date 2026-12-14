import Delegation.Publicity

/-!
With individual ownership of Boolean signals, every nonconstant public
protocol reveals a whole coordinate, even on a restricted domain.
The owner may be selected adaptively and messages may be arbitrary.
-/
namespace Delegation.Symmetric
open First

variable {M : Type} {p : Protocol Nat M} {n d : Nat} {D : Run → Prop}

def Agrees (p : Protocol Nat M) (n d : Nat) (D : Run → Prop) :=
  ∀ x y, D x → D y → Same (individuals n) p d x y

theorem reveals (loc : Local (individuals n) p d) (ne : ¬ Agrees p n d D) :
    ∃ i, i < n ∧ (∃ x y, D x ∧ D y ∧ x i ≠ y i) ∧
      ∀ u v, D u → D v → Same (individuals n) p d u v → u i = v i := by
  classical
  induction d with
  | zero => exact (ne (fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim)).elim
  | succ d ih =>
    by_cases old : Agrees p n d D
    · have diff : ∃ x y i, D x ∧ D y ∧ i < n ∧ p d i x ≠ p d i y := by
        apply Classical.byContradiction
        intro none
        apply ne
        intro x y a b t lt i m
        by_cases past : t < d
        · exact old x y a b t past i m
        · rw [show t = d by omega]
          exact Classical.byContradiction (fun e =>
            none ⟨x,y,i,a,b,List.mem_range.mp m,e⟩)
      obtain ⟨x,y,i,a,b,h,unequal⟩ := diff
      have m : i ∈ (individuals n).people := List.mem_range.mpr h
      have copy (u v : Run) (hu : D u) (hv : D v) (eq : u i = v i) : p d i u = p d i v := by
        refine loc _ (Nat.lt_succ_self _) i m u v ?_ (old u v hu hv)
        intro j seen
        rw [← of_decide_eq_true seen]
        exact eq
      have zx : x i ≠ y i := fun eq => unequal (copy _ _ a b eq)
      refine ⟨i,h,⟨x,y,a,b,zx⟩,?_⟩
      intro u v hu hv eq
      have r := eq d (Nat.lt_succ_self _) _ m
      by_cases e : u i = v i
      · exact e
      exfalso
      apply unequal
      have swap : (x i = u i ∧ v i = y i) ∨ (x i = v i ∧ u i = y i) := by
        cases a' : x i <;> cases b' : y i <;> cases c' : u i <;> cases d' : v i <;>
          simp_all only [Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false,
            not_false_eq_true,or_false,or_true,true_and,false_and]
      rcases swap with ⟨e,f⟩|⟨e,f⟩
      · exact (copy _ _ a hu e).trans (r.trans (copy _ _ hv b f))
      · exact (copy _ _ a hv e).trans (r.symm.trans (copy _ _ hu b f))
    · have small : Local (individuals n) p d := fun t h => loc t (by omega)
      obtain ⟨i,h,diff,input⟩ := ih small old
      exact ⟨i,h,diff,fun u v a b eq => input u v a b (restrict eq (Nat.le_succ _))⟩

end Delegation.Symmetric
