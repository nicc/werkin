import Delegation.CountBatch

/-! Each possible reply pattern needs its own continuation. The number
of future records may depend on how many positive replies arrived. -/
namespace Delegation.Symmetric
open First Thresholds

def Many {M : Type} (p : Protocol Nat M) (n d : Nat) (D : Run → Prop) (size : Nat) :=
  ∃ rs : List Run, size ≤ rs.length ∧ rs.Pairwise (Different (individuals n) p d) ∧
    ∀ x, x ∈ rs → D x

variable {M A : Type} {p : Protocol Nat M} {n d t r : Nat} {f : Nat → A}
  {K : Keys} {a : Run} {bs rs xs : List Nat}

theorem combine {i left right : Nat} (clean : (i::xs).Nodup)
    (fixed : Revealed p n d (Slice (i::xs) a) i)
    (l : Many p n d (Slice xs (setFlag a i false)) left)
    (h : Many p n d (Slice xs (setFlag a i true)) right) :
    Many p n d (Slice (i::xs) a) (left+right) := by
  obtain ⟨u,lm,ld,lu⟩ := l
  obtain ⟨v,rm,rd,rv⟩ := h
  refine ⟨u++v,by rw [List.length_append]; omega,List.pairwise_append.mpr ⟨ld,rd,?_⟩,?_⟩
  · intro x m y k eq
    obtain ⟨hx,lx⟩ := free clean (lu _ m)
    obtain ⟨hy,ly⟩ := free clean (rv _ k)
    exact Bool.false_ne_true (lx.symm.trans ((fixed x y hx hy eq).trans ly))
  · intro x m
    rcases List.mem_append.mp m with l|r
    · exact (free clean (lu x l)).1
    · exact (free clean (rv x r)).1

def Bound {M : Type} (p : Protocol Nat M) (n d t r : Nat) (A' : Type) :=
  ∀ {xs : List Nat} {a : Run} {f : Nat → A'} {K : Keys},
    xs.Nodup → Changes f K → SolvesSlice p n d xs a f →
    Agrees p n t (Slice xs a) → Many p n d (Slice xs a) (cost r xs.length K)

theorem some_change {j : Nat} (nonempty : 0 < j) (on : active (j+1) K = true) :
    active j K = true ∨ active j (Thresholds.lower K) = true := by
  obtain ⟨k,l,h,m⟩ := active_iff.mp on
  by_cases a : k ≤ j
  · exact Or.inl (active_iff.mpr ⟨k,l,a,m⟩)
  · exact Or.inr (active_iff.mpr ⟨j,nonempty,Nat.le_refl _,by
      change K (j+1) = true
      rwa [show j+1 = k by omega]⟩)

theorem count_group (next : Bound p n d (t+1) r A) (time : t+1+r = d)
    (clean : (bs++rs).Nodup) (e : Changes f K) (v : SolvesSlice p n d (bs++rs) a f)
    (h : Batch p n t (Slice (bs++rs) a) bs) :
    Many p n d (Slice (bs++rs) a) (fan bs.length K (cost r rs.length)) ∧
    (r = 0 → active (bs++rs).length K = true → rs.length = 0) := by
  induction bs generalizing f K a with
  | nil =>
    have same : Agrees p n (t+1) (Slice rs a) :=
      fun x y hx hy => (h x y hx hy).mpr (by simp [On])
    refine ⟨next clean e v same,?_⟩
    intro zero on
    have eq : d = t+1 := by omega
    have bad := difference e on clean v
    exact (bad (eq.symm ▸ same)).elim
  | cons i bs ih =>
    have rest := (List.nodup_cons.mp clean).2
    have cv := List.Perm.refl (i::(bs++rs))
    obtain ⟨l,lo⟩ := ih rest e (cut clean cv v false) (residual_batch clean h false)
    obtain ⟨u,hi⟩ := ih rest (raised e) (cut clean cv v true) (residual_batch clean h true)
    have fixed : Revealed p n d (Slice (i::(bs++rs)) a) i :=
      fun x y hx hy same => (h x y hx hy).mp (restrict same (by omega)) _ List.mem_cons_self
    refine ⟨combine clean fixed l u,?_⟩
    intro z on
    by_cases empty : rs.length = 0
    · exact empty
    · have nonempty : 0 < (bs++rs).length := by rw [List.length_append]; omega
      exact (some_change nonempty on).elim (lo z) (hi z)

theorem count_lower (loc : Local (individuals n) p d) (time : t+r = d) :
    Bound p n d t r A := by
  induction r generalizing t with
  | zero =>
    intro xs a f K _ _ _ _
    exact ⟨[a],Nat.le_refl _,by simp,by intro x m; rw [List.mem_singleton.mp m]; exact fun _ _ => rfl⟩
  | succ r ih =>
    intro xs a f K clean e v same
    obtain ⟨bs,rs,index,h⟩ := one_batch loc (by omega : t < d) same
    rw [reorder_slice index a] at h
    have time' : t+1+r = d := by omega
    obtain ⟨⟨ys,len,diff,inc⟩,lastCond⟩ :=
      count_group (ih time') time' (index.nodup clean) e (reorder index v) h
    rw [reorder_slice index a,index.length_eq]
    refine ⟨ys,?_,diff,inc⟩
    have size : bs.length ≤ (bs++rs).length := by rw [List.length_append]; omega
    have cap := test (K := K) (d := r) size (fun z on => by
      rw [List.length_append,lastCond z on]; omega)
    rw [offer,show (bs++rs).length - bs.length = rs.length by rw [List.length_append]; omega] at cap
    exact Nat.le_trans cap len

end Delegation.Symmetric
