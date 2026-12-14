import Delegation.CountCalendar

namespace Delegation.Symmetric
open First Thresholds

variable {M A : Type} {p : Protocol Nat M} {n t d : Nat}
  {a : Run} {xs ys bs rs ds schedule : List Nat} {K : Keys} {f : Nat → A} {F : Run → A}

def FixedBound (p : Protocol Nat M) (n t d : Nat) (F : Run → A) (ds : List Nat) :=
  ∀ {xs : List Nat} {a : Run} {f : Nat → A} {K : Keys}, xs.Nodup → Changes f K →
    SolvesSlice p n d xs a f → Agrees p n t (Slice xs a) →
    (∀ x, Slice xs a x → Valid n x) → (∀ x, Slice xs a x → F x = f (tally xs x)) →
    Closed p n t (Slice xs a) → Many p n d (Slice xs a) (fixedCost ds xs.length K)

theorem fixed_group (next : FixedBound p n (t+1) d F ds) (lt : t < d)
    (clean : (bs++rs).Nodup) (e : Changes f K) (v : SolvesSlice p n d (bs++rs) a f)
    (h : Batch p n t (Slice (bs++rs) a) bs)
    (old : Restricted p n t F (bs++rs) a f) :
    Many p n d (Slice (bs++rs) a) (fan bs.length K (fixedCost ds rs.length)) := by
  induction bs generalizing f K a with
  | nil =>
    have same : Agrees p n (t+1) (Slice rs a) :=
      fun x y hx hy => (h x y hx hy).mpr (by simp [On])
    exact next clean e v same old.valid old.gives old.back
  | cons i bs ih =>
    have rest := (List.nodup_cons.mp clean).2
    have cv := List.Perm.refl (i::(bs++rs))
    have l := ih rest e (cut clean cv v false) (residual_batch clean h false)
      (restrict_child clean old h false)
    have u := ih rest (raised e) (cut clean cv v true) (residual_batch clean h true)
      (restrict_child clean old h true)
    have fixed : Revealed p n d (Slice (i::(bs++rs)) a) i :=
      fun x y hx hy same => (h x y hx hy).mp (restrict same lt) _ List.mem_cons_self
    exact combine clean fixed l u

theorem fixed_bound (loc : Local (individuals n) p d) (cal : Calendar p n F schedule)
    (index : ∀ j, ds[j]? = schedule[t+j]?) (time : t + ds.length + 1 = d) :
    FixedBound p n t d F ds := by
  induction ds generalizing t with
  | nil =>
    intro xs a f K clean e v same _ _ _
    exact count_lower loc (by simpa using time : t+1=d) clean e v same
  | cons b ds ih =>
    intro xs a f K clean e v same ok gives closed
    rw [fixedCost]
    split
    · rename_i on
      have lt : t < d := by omega
      obtain ⟨bs,rs,perm,h⟩ := one_batch loc lt same
      have here : schedule[t]? = some b := by simpa using (index 0).symm
      have nd := perm.nodup clean
      have len : bs.length = b := cal t b here xs a clean ok same closed (varies clean e on gives)
        bs ((List.sublist_append_left _ _).nodup nd)
          (fun _ m => perm.mem_iff.mpr (List.mem_append.mpr (.inl m))) h
      have grow : ∀ j, ds[j]? = schedule[t+1+j]? := by
        intro j
        rw [show t+1+j=t+(j+1) by omega]
        exact index (j+1)
      rw [List.length_cons] at time
      have next : FixedBound p n (t+1) d F ds := ih grow (by omega)
      have rest : Restricted p n t F xs a f :=
        ⟨ok,gives,fun x y hx hy a => closed x y hx hy (restrict a (Nat.le_succ _))⟩
      rw [reorder_slice perm a] at h ⊢
      have trans : Restricted p n t F (bs++rs) a f := by
        refine ⟨?_,?_,?_⟩
        · rwa [← reorder_slice perm a]
        · simp only [← reorder_slice perm a,tally,← (perm.filter _).length_eq]
          exact rest.gives
        · rw [← reorder_slice perm a]
          exact rest.back
      rw [← len,perm.length_eq,List.length_append,show bs.length+rs.length-bs.length=rs.length by omega]
      exact fixed_group next lt nd e (reorder perm v) h trans
    · exact ⟨[a],Nat.le_refl _,by simp,by intro x m; rw [List.mem_singleton.mp m]; exact fun _ _ => rfl⟩

theorem precommitted {c : Nat} (e : Changes f K)
    (loc : Local (individuals n) p (ds.length+1))
    (v : Computes p n (ds.length+1) f)
    (cal : Calendar p n (fun x => f (tally (List.range n) x)) ds)
    (lim : Limit (individuals n) p (ds.length+1) c) : fixedCost ds n K ≤ c := by
  have solved : SolvesSlice p n (ds.length+1) (List.range n) ok f := fun x y _ _ => v _ _
  obtain ⟨zs,le,dist,_⟩ := fixed_bound loc cal (ds := ds) (t := 0) (by simp) (by omega)
    List.nodup_range e solved (fun _ _ _ _ _ l => (Nat.not_lt_zero _ l).elim)
    (fun _ u => u) (fun _ _ => rfl) (fun _ _ _ vy _ => vy)
  rw [List.length_range] at le
  exact Nat.le_trans le (lim zs dist)

end Delegation.Symmetric
