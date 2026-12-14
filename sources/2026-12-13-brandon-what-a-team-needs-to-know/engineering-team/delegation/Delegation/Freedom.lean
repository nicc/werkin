import Delegation.Quota

/-!
Classify every order that can receive positive probability. Exactly
the tight groups constrain which orders are possible. All compatible
orders can be given a constructive minimum probability one at a time.
-/
namespace Delegation.Quota
open Completion Load Lottery Subset

variable {X : Type} [DecidableEq X] (g : Suite X)
variable {p ws xs : List X} {u : X → Nat}

def Respects (ws : List X) (u : X → Nat) (p : List X) :=
  ∀ xs, Part xs ws → total xs u = need g xs → (p.take xs.length).Perm xs

def Appears (ws : List X) (u : X → Nat) (p : List X) :=
  ∃ l w, Meets g ws u l ∧ (w,p) ∈ l ∧ 0 < w

theorem exact_prefix (clean : p.Nodup) (front : (p.take xs.length).Perm xs) :
    total xs (price g p) = need g xs := by
  rw [← Sums.perm front,← need_perm g front,← conserved g (List.take_sublist _ _ |>.nodup clean)]
  apply Sums.congr
  intro i hi
  rw [price,price]
  have h := before g hi (p.drop xs.length)
  rw [List.take_append_drop] at h
  rw [h]

theorem constraints (scale : 0 < g.scale) (positive : ∀ i, 0 < g.time i)
    (clean : ws.Nodup) (ok : Appears g ws u p) : Respects g ws u p := by
  rintro xs sub tight
  obtain ⟨l,w,meets,mem,pos⟩ := ok
  have h := tight_everywhere g (cost := price g) (l := l) (ws := ws)
    (fun x h ys part => bound g ((meets.valid x h).symm.nodup
      clean) ⟨part.1,fun _ member => (meets.valid x h).symm.subset (part.2 member)⟩)
    meets.target sub tight mem pos
  exact rigid_order g scale positive sub.1
    (fun _ hi => (meets.valid _ mem).symm.subset (sub.2 hi)) h

theorem slack (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws u)
    (respect : Respects g ws u p) : Condition g ws u p 1 (need g ws) := by
  intro xs sub
  have legal := ok xs sub
  rw [Nat.one_mul,Nat.add_mul,Nat.one_mul]
  by_cases full : total xs u = need g xs
  · rw [full,exact_prefix g (order.symm.nodup clean) (respect _ sub full)]
    exact Nat.le_refl _
  · have cap : total xs (price g p) ≤ need g ws := by
      have h := split_cost clean sub (price g p)
      have total_cost : total ws (price g p) = need g ws :=
        (Sums.perm order.symm _).trans ((conserved g (order.symm.nodup clean)).trans (need_perm g order))
      omega
    have extra : need g xs + 1 ≤ total xs u := by omega
    have room := Nat.mul_le_mul_left (need g ws) extra
    rw [Nat.mul_add,Nat.mul_one] at room
    omega

theorem positive_mass {a b : Nat} (yes : 0 < a) (ok : Feasible g ws u p a b) :
    Appears g ws u p := by
  obtain ⟨l,live,_,works⟩ := ok
  refine ⟨_,a*size l*1,works,List.mem_append.mpr (.inl ?_),by rw [Nat.mul_one]; exact Nat.mul_pos yes live⟩
  exact List.mem_map.mpr ⟨(1,p),List.mem_cons_self,rfl⟩

theorem support (scale : 0 < g.scale) (positive : ∀ i, 0 < g.time i)
    (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws u) :
    Appears g ws u p ↔ Respects g ws u p :=
  ⟨constraints g scale positive clean, fun h =>
    positive_mass g (by decide : 0 < 1)
      ((exact g clean order (by omega : 0 < 1+need g ws)).mpr (slack g clean order ok h))⟩

end Delegation.Quota
