import Delegation.PublicPivot
import Delegation.SymmetricMemory

/-! A restricted set of free coordinates. All remaining inputs are
fixed. The order in which the protocol chooses coordinates is unrestricted. -/
namespace Delegation.Symmetric
open First Thresholds

def tally (xs : List Nat) (x : Run) := (xs.filter x).length
def Slice (xs : List Nat) (a x : Run) := ∀ i, i ∉ xs → x i = a i
def setFlag (a : Run) (i : Nat) (b : Bool) : Run := fun j => if j = i then b else a j

variable {xs : List Nat} {i : Nat} {a x : Run} {b : Bool}

theorem free (clean : (i::xs).Nodup) (h : Slice xs (setFlag a i b) x) :
    Slice (i::xs) a x ∧ x i = b := by
  constructor
  · intro j out
    have ne : j ≠ i := fun e => out (by simp [e])
    rw [h j (fun l => out (List.mem_cons_of_mem _ l))]
    simp [setFlag,ne]
  · rw [h i (List.nodup_cons.mp clean).1]
    simp [setFlag]

theorem count_possible (xs : List Nat) (clean : xs.Nodup) (a : Run)
    (k : Nat) (l : k ≤ xs.length) :
    ∃ x, Slice xs a x ∧ tally xs x = k := by
  induction xs generalizing a k with
  | nil =>
    exact ⟨a,fun _ _ => rfl,by simpa [tally] using (Nat.eq_zero_of_le_zero l).symm⟩
  | cons i xs ih =>
    rw [List.length_cons] at l
    obtain ⟨x,domain,cnt⟩ := ih (List.nodup_cons.mp clean).2
      (setFlag a i (decide (0 < k))) (k-1) (by omega)
    obtain ⟨h,e⟩ := free clean domain
    refine ⟨x,h,?_⟩
    unfold tally at cnt ⊢
    rw [List.filter_cons,e]
    split <;> simp_all <;> omega

variable {M A : Type} {p : Protocol Nat M} {n d : Nat} {f : Nat → A} {K : Keys}

def SolvesSlice (p : Protocol Nat M) (n d : Nat) (xs : List Nat) (a : Run) (f : Nat → A) :=
  ∀ x y, Slice xs a x → Slice xs a y → Same (individuals n) p d x y →
    f (tally xs x) = f (tally xs y)

theorem difference (e : Changes f K) (on : active xs.length K = true)
    (clean : xs.Nodup) (v : SolvesSlice p n d xs a f) : ¬ Agrees p n d (Slice xs a) := by
  intro agree
  obtain ⟨_|j,l,h,m⟩ := active_iff.mp on
  · omega
  obtain ⟨x,hx,cx⟩ := count_possible xs clean a j (by omega)
  obtain ⟨y,hy,cy⟩ := count_possible xs clean a (j+1) h
  have eq := v _ _ hx hy (agree _ _ hx hy)
  rw [cx,cy] at eq
  exact (e j).mp m eq

theorem cut {ys : List Nat} (clean : xs.Nodup) (index : xs.Perm (i::ys))
    (v : SolvesSlice p n d xs a f) (b : Bool) :
    SolvesSlice p n d ys (setFlag a i b) (if b then lift f else f) := by
  have branch (z : Run) (h : Slice ys (setFlag a i b) z) :
      Slice xs a z ∧ tally xs z = if b then tally ys z+1 else tally ys z := by
    obtain ⟨smaller,head⟩ := free (index.nodup clean) h
    refine ⟨fun j m => smaller j (fun h => m (index.mem_iff.mpr h)),?_⟩
    rw [tally,(index.filter _).length_eq,List.filter_cons,head]
    cases b <;> simp [tally]
  intro x y hx hy agree
  obtain ⟨dx,l⟩ := branch x hx
  obtain ⟨dy,r⟩ := branch y hy
  have eq := v x y dx dy agree
  rw [l,r] at eq
  cases b <;> simpa [lift] using eq

end Delegation.Symmetric
