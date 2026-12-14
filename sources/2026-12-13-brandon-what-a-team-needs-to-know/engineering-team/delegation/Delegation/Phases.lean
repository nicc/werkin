import Delegation.Freedom
import Delegation.TargetGroups

/-!
Every tight set turns out to be a cumulative deadline class. Every
inside target is due by the group's total running time. Each outside
target has to leave that much time and its own duration. Thus the
forced barriers form a chain and any internal rearrangement of the
resulting phases can occur.
-/
namespace Delegation.TargetGroups
open Completion Load Detection Subset

variable {X : Type} [DecidableEq X] (g : Suite X) {ws xs ys p : List X} {h : X → Nat} {i : X}

theorem earlier (pos : 0 < g.time i) (ok : Legal g ws (budget g h))
    (part : Part xs ws) (tight : total xs (budget g h) = need g xs) (hi : i ∈ xs) :
    h i ≤ g.scale * duration g xs := by
  have perm := List.perm_cons_erase hi
  have sub : Part (xs.erase i) ws :=
    ⟨(List.nodup_cons.mp (perm.nodup part.1)).2,
      fun _ mem => part.2 (perm.symm.subset (List.mem_cons_of_mem _ mem))⟩
  have before := ok _ sub
  have eq : duration g xs = duration g (i::xs.erase i) := Sums.perm perm _
  rw [need_perm g perm,head,Sums.perm perm,← eq] at tight
  change 2*g.time i*h i + total (xs.erase i) (budget g h) = _ at tight
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*g.time i)
  omega

omit [DecidableEq X] in
theorem later (pos : 0 < g.time i) (ok : Legal g ws (budget g h))
    (part : Part xs ws) (tight : total xs (budget g h) = need g xs)
    (hi : i ∈ ws) (out : i ∉ xs) :
    g.scale * (duration g xs + g.time i) ≤ h i := by
  have larger : Part (i::xs) ws := by
    refine ⟨List.nodup_cons.mpr ⟨out,part.1⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with eq|mem
    · exact eq.symm ▸ hi
    · exact part.2 mem
  have bound := ok _ larger
  rw [head,Orbit.dur_cons,Nat.add_comm (g.time i)] at bound
  change _ ≤ 2*g.time i*h i + total xs (budget g h) at bound
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*g.time i)
  omega

theorem deadline_class (scale : 0 < g.scale) (pos : ∀ i, 0 < g.time i)
    (clean : ws.Nodup) (ok : Legal g ws (budget g h)) (part : Part xs ws)
    (tight : total xs (budget g h) = need g xs) :
    xs.Perm (due ws h (g.scale * duration g xs)) := by
  apply Subset.perm part.1 (clear clean _ _).1
  intro i
  rw [here]
  refine ⟨fun mem => ⟨part.2 mem,earlier g (pos _) ok part tight mem⟩,?_⟩
  rintro ⟨mem,le⟩
  by_cases present : i ∈ xs
  · exact present
  have bound := later g (pos _) ok part tight mem present
  rw [Nat.mul_add] at bound
  have := Nat.mul_pos scale (pos i)
  omega

theorem chain (scale : 0 < g.scale) (pos : ∀ i, 0 < g.time i)
    (clean : ws.Nodup) (ok : Legal g ws (budget g h))
    (x : Part xs ws) (y : Part ys ws)
    (a : total xs (budget g h) = need g xs) (b : total ys (budget g h) = need g ys) :
    xs ⊆ ys ∨ ys ⊆ xs := by
  have l := deadline_class g scale pos clean ok x a
  have r := deadline_class g scale pos clean ok y b
  have m {d e : Nat} (le : d ≤ e) : due ws h d ⊆ due ws h e := by
    intro i mem
    obtain ⟨hi,hd⟩ := (here _).mp mem
    exact (here _).mpr ⟨hi,Nat.le_trans hd le⟩
  rcases Nat.le_total (g.scale*duration g xs) (g.scale*duration g ys) with le|le
  · exact .inl fun _ hi => r.symm.subset (m le (l.subset hi))
  · exact .inr fun _ hi => l.symm.subset (m le (r.subset hi))

def Fixed (ws : List X) (h : X → Nat) (p : List X) :=
  ∀ s, s ∈ groups ws h → total s (budget g h) = need g s → (p.take s.length).Perm s

theorem all_orders (scale : 0 < g.scale) (pos : ∀ i, 0 < g.time i)
    (clean : ws.Nodup) (order : p.Perm ws) (ok : Legal g ws (budget g h)) :
    Quota.Appears g ws (budget g h) p ↔ Fixed g ws h p := by
  rw [Quota.support g scale pos clean order ok]
  constructor
  · intro allowed s mem
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
    exact allowed _ (clear clean _ _)
  · intro fixed s part tight
    have q := deadline_class g scale pos clean ok part tight
    have eq := tight
    rw [Sums.perm q,need_perm g q] at eq
    rw [q.length_eq]
    exact (fixed _ (appears _ _ _) eq).trans q.symm

end Delegation.TargetGroups
