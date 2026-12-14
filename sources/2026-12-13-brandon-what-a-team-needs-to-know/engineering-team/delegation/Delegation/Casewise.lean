import Delegation.Accounts
import Delegation.Sums

/-!
Preserve resource use separately for every case, even if costs are
usually assessed only in aggregate. The same frontier can then be used
with different post-job reporting rules.
-/
namespace Delegation.Casewise
open Planner Pareto Accounts Load

variable {W Q A : Type} {k : Nat} [DecidableEq W]

def path (t : Acquire.Task W Q A) (meter : Fin k → W → Q → Nat)
    (p : Plan Q A) (w : W) : Cost k := fun i => Load.path t (meter i) w p

def index (ws : List W) (j : Fin ws.length) (i : Fin k) : Fin (k*ws.length) :=
  ⟨k*j.val + i.val,by
    have h := Nat.mul_le_mul_left k (show j.val + 1 ≤ ws.length by omega)
    rw [Nat.mul_succ] at h
    omega⟩

def per (ws : List W) (meter : Fin k → W → Q → Nat) (axis : Fin (k*ws.length)) :
    Account W Q := .sum fun w q =>
  if hi : axis.val % k < k then
    if ws[axis.val / k]? = some w then meter ⟨_,hi⟩ w q else 0
  else 0

theorem selected (ws : List W) (meter : Fin k → W → Q → Nat) (j : Fin ws.length) (i : Fin k) :
    per ws meter (index ws j i) =
      Account.sum (fun v q => if ws.get j = v then meter i v q else 0) := by
  unfold per
  congr 1
  funext v q
  have rem : (index ws j i).val % k = i.val := by
    rw [index,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  have quo : (index ws j i).val / k = j.val := by
    rw [index,Nat.mul_add_div (by omega),Nat.div_eq_of_lt i.isLt,Nat.add_zero]
  rw [dif_pos (by omega : (index ws j i).val % k < k)]
  simp only [quo,List.getElem?_eq_getElem j.isLt,List.get_eq_getElem,Option.some.injEq]
  have eq (h) : (⟨(index ws j i).val % k,h⟩ : Fin k) = i := Fin.ext rem
  rw [eq]

theorem gate (t : Acquire.Task W Q A) (price : W → Q → Nat)
    (p : Plan Q A) (u v : W) :
    Load.path t (fun w q => if u = w then price w q else 0) v p =
      if u = v then Load.path t price v p else 0 := by
  by_cases eq : u = v
  · simp [Load.path,eq]
  · simp only [Load.path,if_neg eq,Sums.constant,Nat.mul_zero]

theorem bill (t : Acquire.Task W Q A) (ws : List W) (distinct : ws.Nodup)
    (meter : Fin k → W → Q → Nat) (p : Plan Q A) (j : Fin ws.length) (i : Fin k) :
    value t ws p (per ws meter (index ws j i)) = path t meter p (ws.get j) i := by
  rw [selected,value,Load.cost]
  simp only [gate]
  exact Sums.spike distinct (ws.get_mem j) (fun w => Load.path t (meter i) w p)

def menu (t : Acquire.Task W Q A) (ws : List W) (meter : Fin k → W → Q → Nat) (b : Nat) :=
  (Accounts.solve t (per ws meter) ws b).map Prod.snd

theorem allowed {t : Acquire.Task W Q A} (full : Acquire.Full t) {ws : List W}
    {meter : Fin k → W → Q → Nat} {b : Nat} {p : Plan Q A} (mem : p ∈ menu t ws meter b) :
    Acquire.Works t ws b p := by
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp mem
  exact ((Accounts.frontier t _ _ _ full).sound _ h).1

theorem covers {t : Acquire.Task W Q A} (full : Acquire.Full t) {ws : List W} (distinct : ws.Nodup)
    (meter : Fin k → W → Q → Nat) {b : Nat} {p : Plan Q A} (ok : Acquire.Works t ws b p) :
    ∃ q, q ∈ menu t ws meter b ∧ ∀ w, w ∈ ws → Le (path t meter q w) (path t meter p w) := by
  have front := Accounts.frontier t (per ws meter) ws b full
  obtain ⟨z,mem,le⟩ := front.covers (fun i => value t ws p (per ws meter i),p)
    ⟨ok,fun _ => rfl⟩
  refine ⟨z.2,List.mem_map.mpr ⟨z,mem,rfl⟩,?_⟩
  intro w hw i
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
  have h := le (index ws j i)
  change z.1 (index ws j i) ≤ value t ws p (per ws meter (index ws j i)) at h
  rw [(front.sound _ mem).2,bill _ _ distinct,bill _ _ distinct] at h
  exact h

end Delegation.Casewise
