import Delegation.PublicMemory
import Delegation.Gap

/-!
Giving the minimum number of public records leaves no slack in either
subproblem of a coordinate which the record necessarily reveals.
-/
namespace Delegation.Symmetric
open First Thresholds

variable {M A : Type} {p : Protocol Nat M} {n d c t : Nat} {f : Nat → A} {K : Keys}
  {xs ys : List Nat} {a : Run} {i : Nat}

def Budget (p : Protocol Nat M) (n d : Nat) (D : Run → Prop) (c : Nat) :=
  ∀ rs : List Run, rs.Pairwise (Different (individuals n) p d) →
    (∀ x, x ∈ rs → D x) → rs.length ≤ c

def Revealed (p : Protocol Nat M) (n d : Nat) (D : Run → Prop) (i : Nat) :=
  ∀ x y, D x → D y → Same (individuals n) p d x y → x i = y i

theorem branch {u : Run} {b : Bool} (clean : xs.Nodup) (index : xs.Perm (i::ys))
    (h : Slice ys (setFlag a i b) u) : Slice xs a u ∧ u i = b :=
  ⟨fun j l => (free (index.nodup clean) h).1 j (fun m => l (index.mem_iff.mpr m)),
    (free (index.nodup clean) h).2⟩

theorem both_cost {u v : List Run} (clean : xs.Nodup) (index : xs.Perm (i::ys))
    (tight : Budget p n d (Slice xs a) c) (fixed : Revealed p n d (Slice xs a) i)
    (left : u.Pairwise (Different (individuals n) p d))
    (right : v.Pairwise (Different (individuals n) p d))
    (inside : ∀ x, x ∈ u → Slice ys (setFlag a i false) x)
    (outside : ∀ x, x ∈ v → Slice ys (setFlag a i true) x) :
    u.length + v.length ≤ c := by
  rw [← List.length_append]
  apply tight
  · refine List.pairwise_append.mpr ⟨left,right,?_⟩
    intro x m y l eq
    obtain ⟨x',b⟩ := branch clean index (inside x m)
    obtain ⟨y',c⟩ := branch clean index (outside y l)
    exact Bool.false_ne_true (b.symm.trans ((fixed x y x' y' eq).trans c))
  · intro x m
    rcases List.mem_append.mp m with l|r
    · exact (branch clean index (inside x l)).1
    · exact (branch clean index (outside x r)).1

theorem exact_children (loc : Local (individuals n) p d)
    (clean : xs.Nodup) (index : xs.Perm (i::ys))
    (e : Changes f K) (v : SolvesSlice p n d xs a f) (on : active xs.length K = true)
    (tight : Budget p n d (Slice xs a) (capacity xs.length K))
    (fixed : Revealed p n d (Slice xs a) i) :
    Budget p n d (Slice ys (setFlag a i false)) (capacity ys.length K) ∧
    Budget p n d (Slice ys (setFlag a i true)) (capacity ys.length (Thresholds.lower K)) := by
  have rest := (List.nodup_cons.mp (index.nodup clean)).2
  have len : xs.length = ys.length + 1 := index.length_eq
  rw [len] at on tight
  rw [capacity,if_pos on] at tight
  constructor
  · intro u left h
    obtain ⟨z,m,r,l⟩ := enough loc rest (raised e) (cut clean index v true)
    have := both_cost clean index tight fixed left r h l
    omega
  · intro u right h
    obtain ⟨z,m,r,l⟩ := enough loc rest e (cut clean index v false)
    have := both_cost clean index tight fixed r right l h
    omega

theorem one_class {D : Run → Prop} (h : Budget p n d D 1) : Agrees p n d D := by
  intro x y a b
  apply Classical.byContradiction
  intro ne
  have impossible := h [x,y] (by simpa [Different]) (by
    intro u m
    simp at m
    rcases m with rfl|rfl <;> assumption)
  change 2 ≤ 1 at impossible
  omega

end Delegation.Symmetric
