import Delegation.Minimax
import Delegation.Shortlist

/-!
For detection targets the critical groups have an especially useful
form. It is enough to check the cumulative classes in order of the
requested deadlines, even for unequal check durations.
-/
namespace Delegation.TargetGroups
open Load Subset Completion Detection

variable {X : Type} (g : Suite X) {ws xs ys : List X} {h : X → Nat} {i : X}

def due (ws : List X) (h : X → Nat) (d : Nat) :=
  ws.filter (fun i => decide (h i ≤ d))

theorem here (d : Nat) : i ∈ due ws h d ↔ i ∈ ws ∧ h i ≤ d := by simp [due]

theorem clear (ok : ws.Nodup) (h : X → Nat) (d : Nat) : Part (due ws h d) ws :=
  ⟨List.filter_sublist.nodup ok,List.filter_sublist.subset⟩

def Groups (ws : List X) (h : X → Nat) :=
  ∀ d, need g (due ws h d) ≤ total (due ws h d) (budget g h)

theorem head (i : X) (ys : List X) :
    need g (i::ys) = need g ys + 2*g.time i*(g.scale*duration g (i::ys)) := by
  change g.scale * Orbit.base g (i::ys) = g.scale * Orbit.base g ys + _
  rw [Orbit.base_cons,Orbit.dur_cons,Nat.mul_add]
  ac_rfl

theorem credit (h : X → Nat) (i : X) (t : Nat) (le : h i ≤ g.scale*t) :
    budget g h i ≤ fee g i t := by
  rw [budget,fee]
  exact Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_of_eq (by ac_rfl))

variable [DecidableEq X]

theorem inside (clean : ws.Nodup) (sub : Part xs ws) (ok : Groups g ws h)
    (short : ∀ i, i ∈ xs → h i ≤ g.scale*duration g xs) :
    need g xs ≤ total xs (budget g h) := by
  let d := g.scale*duration g xs
  let block := due ws h d
  have part : Part xs block :=
    ⟨sub.1,fun i mem => (here d).mpr ⟨sub.2 mem,short i mem⟩⟩
  have uniq := (clear clean h d).1
  have p := partition uniq part
  have le : total (rest block xs) (budget g h) ≤
      total (rest block xs) (fun i => fee g i (duration g xs)) := by
    apply mono
    intro i hi
    exact credit g h i _ ((here d).mp (outside.mp hi).1).2
  have bound := ok d
  rw [← need_perm g p,join,← Sums.perm p,Sums.append] at bound
  unfold block at le
  omega

theorem only_groups (clean : ws.Nodup) : Legal g ws (budget g h) ↔ Groups g ws h := by
  refine ⟨fun good d => good _ (clear clean h d),?_⟩
  intro ok
  suffices ∀ n, ∀ xs, xs.length ≤ n → Part xs ws → need g xs ≤ total xs (budget g h) from
    fun xs => this _ xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs small _
    have nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [nil,Completion.nil]
    exact Nat.zero_le _
  | succ n ih =>
    intro xs small sub
    by_cases late : ∃ i, i ∈ xs ∧ g.scale*duration g xs < h i
    · obtain ⟨a,mem,gt⟩ := late
      have p := List.perm_cons_erase mem
      have rest : Part (xs.erase a) ws :=
        ⟨(List.nodup_cons.mp (p.nodup sub.1)).2,
          fun _ hit => sub.2 (p.symm.subset (List.mem_cons_of_mem _ hit))⟩
      have prev := ih _ (by rw [List.length_erase_of_mem mem]; omega) rest
      have duration_eq : duration g xs = duration g (a::xs.erase a) := Sums.perm p _
      rw [duration_eq] at gt
      rw [need_perm g p,head,Sums.perm p]
      change _ ≤ 2*g.time a*h a + total (xs.erase a) (budget g h)
      rw [Nat.add_comm (2*g.time a*h a)]
      exact Nat.add_le_add prev (Nat.mul_le_mul_left _ (Nat.le_of_lt gt))
    · exact inside g clean sub ok (fun i hi => Nat.le_of_not_lt (fun gt => late ⟨i,hi,gt⟩))

def groups (ws : List X) (h : X → Nat) :=
  (0 :: ws.map h).map (due ws h)

omit [DecidableEq X] in
theorem appears (ws : List X) (h : X → Nat) (d : Nat) : due ws h d ∈ groups ws h := by
  obtain ⟨q,member,le,best⟩ := prior (ws.map h) d
  refine List.mem_map.mpr ⟨q,member,?_⟩
  apply List.filter_congr
  intro i hi
  have ge := best (h i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact decide_eq_decide.mpr ⟨fun x => Nat.le_trans x le,ge⟩

def contradiction (ws : List X) (h : X → Nat) :=
  (groups ws h).find? (fun s => decide (total s (budget g h) < need g s))

theorem certificate (clean : ws.Nodup) :
    contradiction g ws h = none ↔ Legal g ws (budget g h) := by
  rw [only_groups g clean]
  constructor
  · intro none d
    have h := List.find?_eq_none.mp none _ (appears ws h d)
    simpa using h
  · intro ok
    apply List.find?_eq_none.mpr
    intro xs mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    simp [Nat.not_lt_of_ge (ok q)]

omit [DecidableEq X] in
theorem reject (clean : ws.Nodup) (bad : contradiction g ws h = some xs) :
    Part xs ws ∧ total xs (budget g h) < need g xs ∧ ∃ d, due ws h d = xs := by
  obtain ⟨d,_,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some bad)
  have ht := List.find?_some bad
  exact ⟨eq ▸ clear clean h d,by simpa using ht,d,eq⟩

theorem exact (clean : ws.Nodup) (positive : ∀ i, i ∈ ws → 0 < g.time i) :
    (∃ l, Fair g ws h l) ↔ Groups g ws h :=
  (characterize g clean positive h).trans (only_groups g clean)

end Delegation.TargetGroups
