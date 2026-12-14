import Delegation.CountTable

/-!
A fixed schedule commits to the number of newly revealed flags at
each still-undecided public history. The identities may change, and a
resolved case may stop early. The final round can be unrestricted.
-/
namespace Delegation.Symmetric
open First Thresholds

variable {M A : Type} {p : Protocol Nat M} {n t d : Nat}
  {a : Run} {xs ys bs rs : List Nat} {K : Keys} {f : Nat → A}

def Valid (n : Nat) := Slice (List.range n) ok

def Closed (p : Protocol Nat M) (n t : Nat) (D : Run → Prop) :=
  ∀ x y, D x → Valid n y → Same (individuals n) p t x y → D y

def Calendar (p : Protocol Nat M) (n : Nat) (F : Run → A) (ds : List Nat) :=
  ∀ t b, ds[t]? = some b → ∀ xs a, xs.Nodup →
    (∀ x, Slice xs a x → Valid n x) → Agrees p n t (Slice xs a) →
    Closed p n t (Slice xs a) →
    (∃ x y, Slice xs a x ∧ Slice xs a y ∧ F x ≠ F y) →
    ∀ js, js.Nodup → js ⊆ xs → Batch p n t (Slice xs a) js → js.length = b

def fixedCost : List Nat → Nat → Keys → Nat
  | [],m,K => cost 1 m K
  | b::ds,m,K => if active m K then fan b K (fixedCost ds (m-b)) else 1

theorem varies (clean : xs.Nodup) (e : Changes f K) (on : active xs.length K = true)
    {F : Run → A} (same : ∀ x, Slice xs a x → F x = f (tally xs x)) :
    ∃ x y, Slice xs a x ∧ Slice xs a y ∧ F x ≠ F y := by
  obtain ⟨_|j,l,h,m⟩ := active_iff.mp on
  · omega
  obtain ⟨x,hx,cx⟩ := count_possible xs clean a j (by omega)
  obtain ⟨y,hy,cy⟩ := count_possible xs clean a (j+1) h
  refine ⟨x,y,hx,hy,?_⟩
  rw [same x hx,same y hy,cx,cy]
  exact (e j).mp m

structure Restricted (p : Protocol Nat M) (n t : Nat) (F : Run → A)
    (xs : List Nat) (a : Run) (f : Nat → A) : Prop where
  valid : ∀ x, Slice xs a x → Valid n x
  gives : ∀ x, Slice xs a x → F x = f (tally xs x)
  back : ∀ x y, Slice xs a x → Valid n y → Same (individuals n) p (t+1) x y →
    Slice xs a y

theorem restrict_child {F : Run → A} {i : Nat} (clean : (i::xs).Nodup)
    (h : Restricted p n t F (i::xs) a f) (batch : Batch p n t (Slice (i::xs) a) (i::bs)) (b : Bool) :
    Restricted p n t F xs (setFlag a i b) (if b then lift f else f) := by
  constructor
  · exact fun _ u => h.valid _ (free clean u).1
  · intro x hx
    obtain ⟨dx,e⟩ := free clean hx
    rw [h.gives x dx,tally,List.filter_cons,e]
    cases b <;> simp [tally,lift]
  · intro x y hx hy same
    obtain ⟨dx,fx⟩ := free clean hx
    have dy := h.back x y dx hy same
    have on := (batch x y dx dy).mp same
    intro j no
    by_cases e : j = i
    · rw [e,← on i List.mem_cons_self,fx]; simp [setFlag]
    · rw [dy j (by simp [e,no])]
      simp [setFlag,e]

end Delegation.Symmetric
