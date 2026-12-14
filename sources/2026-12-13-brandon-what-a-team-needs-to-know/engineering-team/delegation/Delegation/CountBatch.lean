import Delegation.CountPolicy

/-!
On any cell of the public history, every sender has either a constant
message or one that reveals its flag completely. The next public record
is exactly equivalent to simultaneous revelation of one subset.
-/
namespace Delegation.Symmetric
open First

variable {M A : Type} {p : Protocol Nat M} {n d t i : Nat}
  {xs bs rs : List Nat} {a : Run} {D : Run → Prop} {f : Nat → A}

def On (bs : List Nat) (x y : Run) := ∀ i, i ∈ bs → x i = y i

def Batch (p : Protocol Nat M) (n t : Nat) (D : Run → Prop) (bs : List Nat) :=
  ∀ x y, D x → D y → (Same (individuals n) p (t+1) x y ↔ On bs x y)

def Moves (p : Protocol Nat M) (n t : Nat) (D : Run → Prop) (i : Nat) :=
  i < n ∧ ∃ x y, D x ∧ D y ∧ p t i x ≠ p t i y

theorem functional (loc : Local (individuals n) p d) (lt : t < d) (m : i < n)
    (same : Agrees p n t D) {x y : Run} (hx : D x) (hy : D y) (v : x i = y i) :
    p t i x = p t i y := by
  refine loc t lt i (List.mem_range.mpr m) x y ?_ (same x y hx hy)
  intro j h
  rwa [← of_decide_eq_true h]

theorem informative (loc : Local (individuals n) p d) (lt : t < d)
    (same : Agrees p n t D) (h : Moves p n t D i) :
    Revealed p n (t+1) D i := by
  obtain ⟨m,u,v,hu,hv,ne⟩ := h
  intro x y hx hy eq
  have s := eq t (Nat.lt_succ_self _) i (List.mem_range.mpr m)
  have h (a : Run) (ha : D a) (diff : x i ≠ y i) : p t i a = p t i y := by
    by_cases e : a i = y i
    · exact functional loc lt m same ha hy e
    · have b : a i = x i := by
        cases l : a i <;> cases c : y i <;> cases r : x i <;> simp_all
      exact (functional loc lt m same ha hx b).trans s
  exact Classical.byContradiction fun e => ne ((h u hu e).trans (h v hv e).symm)

theorem one_batch (loc : Local (individuals n) p d) (lt : t < d)
    (same : Agrees p n t (Slice xs a)) :
    ∃ bs rs : List Nat, xs.Perm (bs++rs) ∧ Batch p n t (Slice xs a) bs := by
  classical
  let selected := fun i => decide (Moves p n t (Slice xs a) i)
  have need (j : Nat) (h : Moves p n t (Slice xs a) j) : j ∈ xs := by
    obtain ⟨m,x,y,hx,hy,ne⟩ := h
    exact Classical.byContradiction fun out => ne (functional loc lt m same hx hy
      ((hx _ out).trans (hy _ out).symm))
  refine ⟨_,_,(List.filter_append_perm selected xs).symm,?_⟩
  intro x y hx hy
  constructor
  · intro eq i mi
    have moves : Moves p n t (Slice xs a) i := of_decide_eq_true (List.mem_filter.mp mi).2
    exact informative loc lt same moves x y hx hy eq
  · intro on r l i m
    by_cases past : r < t
    · exact same x y hx hy r past i m
    rw [show r = t by omega]
    apply Classical.byContradiction
    intro ne
    have moves : Moves p n t (Slice xs a) i := ⟨List.mem_range.mp m,x,y,hx,hy,ne⟩
    exact ne (functional loc lt moves.1 same hx hy
      (on i (List.mem_filter.mpr ⟨need i moves,decide_eq_true moves⟩)))

theorem reorder_slice (index : xs.Perm rs) (a : Run) : Slice xs a = Slice rs a := by
  funext x
  simp only [Slice,index.mem_iff]

theorem reorder (index : xs.Perm rs) (h : SolvesSlice p n d xs a f) :
    SolvesSlice p n d rs a f := by
  unfold SolvesSlice at *
  simp only [reorder_slice index a,tally,(index.filter _).length_eq] at h
  exact h

theorem residual_batch (clean : ((i::bs)++rs).Nodup)
    (h : Batch p n t (Slice ((i::bs)++rs) a) (i::bs)) (b : Bool) :
    Batch p n t (Slice (bs++rs) (setFlag a i b)) bs := by
  intro x y hx hy
  obtain ⟨dx,fx⟩ := free clean hx
  obtain ⟨dy,fy⟩ := free clean hy
  rw [h _ _ dx dy]
  constructor
  · exact fun on j m => on j (List.mem_cons_of_mem _ m)
  · intro on j m
    rcases List.mem_cons.mp m with rfl|m
    · exact fx.trans fy.symm
    · exact on _ m

end Delegation.Symmetric
