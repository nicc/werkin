import Delegation.PublicTight

/-!
If fixing one bit to one value would force a single public record,
other coordinates cannot reveal themselves in the same first round.
-/
namespace Delegation.Symmetric
open First Thresholds

variable {M : Type} {p : Protocol Nat M} {n d t : Nat}
  {xs ys : List Nat} {a : Run} {i : Nat} {b : Bool}

theorem inherit (clean : xs.Nodup) (index : xs.Perm (i::ys))
    (h : Agrees p n t (Slice xs a)) (b : Bool) :
    Agrees p n t (Slice ys (setFlag a i b)) :=
  fun _ _ u v => h _ _ (branch clean index u).1 (branch clean index v).1

theorem switch {u : Run} {c : Bool} (h : Slice ys (setFlag a i b) u) :
    Slice ys (setFlag a i c) (setFlag u i c) := by
  intro j m
  by_cases e : j = i
  · simp [setFlag,e]
  · have eq := h j m
    simp [setFlag,e] at eq ⊢
    exact eq

theorem pause (loc : Local (individuals n) p d) (lt : t < d)
    (clean : xs.Nodup) (index : xs.Perm (i::ys))
    (h : Agrees p n t (Slice xs a)) {c : Bool}
    (force : Agrees p n d (Slice ys (setFlag a i c))) (b : Bool) :
    Agrees p n (t+1) (Slice ys (setFlag a i b)) := by
  intro x y hx hy r l j m
  have dx := branch clean index hx
  have dy := branch clean index hy
  by_cases prior : r < t
  · exact h x y dx.1 dy.1 r prior j m
  rw [show r = t by omega]
  by_cases e : j = i
  · apply loc t lt _ m _ _ _ (h x y dx.1 dy.1)
    intro k v
    have f : j = k := of_decide_eq_true v
    rw [← f,e,dx.2,dy.2]
  · have copy (u : Run) (dom : Slice ys (setFlag a i b) u) :
        p t j u = p t j (setFlag u i c) := by
      have q := branch clean index (switch (c := c) dom)
      refine loc t lt _ m _ _ ?_ (h u _ (branch clean index dom).1 q.1)
      intro k v
      have f : j = k := of_decide_eq_true v
      simp [setFlag,← f,e]
    exact (copy _ hx).trans ((force _ _ (switch hx) (switch hy) t lt j m).trans (copy _ hy).symm)

end Delegation.Symmetric
