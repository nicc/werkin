import Delegation.PublicSlice

/-!
A sharp lower bound for every simultaneous, sequential or adaptive
protocol on independent Boolean inputs with one owner per input.
-/
namespace Delegation.Symmetric
open First Thresholds

variable {M A : Type} {p : Protocol Nat M} {n d c : Nat} {f : Nat → A} {K : Keys}

def Witnesses (p : Protocol Nat M) (n d : Nat) (xs : List Nat) (a : Run) (K : Keys) :=
  ∃ rs : List Run, rs.length = capacity xs.length K ∧
    rs.Pairwise (Different (individuals n) p d) ∧ ∀ x, x ∈ rs → Slice xs a x

theorem enough {f : Nat → A} {K : Keys} (loc : Local (individuals n) p d) {xs : List Nat} {a : Run}
    (clean : xs.Nodup) (e : Changes f K) (v : SolvesSlice p n d xs a f) :
    Witnesses p n d xs a K := by
  cases on : active xs.length K with
  | false => exact ⟨[a],by rw [dormant on]; rfl,by simp,by
      intro x m i _
      rw [List.mem_singleton.mp m]⟩
  | true =>
    obtain ⟨i,_,⟨x,y,hx,hy,neq⟩,forced⟩ := reveals loc (difference e on clean v)
    have mi : i ∈ xs := Classical.byContradiction fun l =>
      neq ((hx i l).trans (hy i l).symm)
    let ys := xs.erase i
    have index : xs.Perm (i::ys) := List.perm_cons_erase mi
    have split := index.nodup clean
    have rest := (List.nodup_cons.mp split).2
    have len : xs.length = ys.length + 1 := index.length_eq
    have small : ys.length < xs.length := by omega
    have neg : SolvesSlice p n d ys (setFlag a i false) f :=
      cut clean index v false
    have pos : SolvesSlice p n d ys (setFlag a i true) (lift f) :=
      cut clean index v true
    obtain ⟨left,ls,ld,li⟩ := enough loc rest e neg
    obtain ⟨right,rs,rd,ri⟩ := enough loc rest (raised e) pos
    have branch {u : Run} {b : Bool} (h : Slice ys (setFlag a i b) u) :
        Slice xs a u ∧ u i = b :=
      ⟨fun j l => (free split h).1 j (fun m => l (index.mem_iff.mpr m)),(free split h).2⟩
    refine ⟨left ++ right,?_,List.pairwise_append.mpr ⟨ld,rd,?_⟩,?_⟩
    · rw [len] at on
      rw [len,capacity,if_pos on,List.length_append,ls,rs]
    · intro l lm r rm same
      obtain ⟨dl,fl⟩ := branch (li l lm)
      obtain ⟨dr,fr⟩ := branch (ri r rm)
      exact Bool.false_ne_true (fl.symm.trans ((forced l r dl dr same).trans fr))
    · intro u m
      rcases List.mem_append.mp m with l|r
      · exact (branch (li u l)).1
      · exact (branch (ri u r)).1
termination_by xs.length
decreasing_by
  · exact small
  · exact small

def Computes (p : Protocol Nat M) (n d : Nat) (f : Nat → A) :=
  ∀ x y, Same (individuals n) p d x y → f (tally (List.range n) x) = f (tally (List.range n) y)

theorem necessary (e : Changes f K) (loc : Local (individuals n) p d)
    (v : Computes p n d f) (lim : Limit (individuals n) p d c) :
    capacity n K ≤ c := by
  have solved : SolvesSlice p n d (List.range n) ok f := fun x y _ _ => v x y
  obtain ⟨rs,len,h,_⟩ := enough loc List.nodup_range e solved
  simpa [len] using lim rs h

end Delegation.Symmetric
