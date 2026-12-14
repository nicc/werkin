import Delegation.SharedCauses
import Delegation.Optimization
import Delegation.Counting
import Delegation.Tables

/-! A finite provenance brief. A reading has a list of possible causes
of corruption, a cost, and one clean string per scenario. The decoder
is required to recover the requested decision, not the entire case. -/
namespace Delegation.Contamination

def groups : List String → Nat → List (List String)
  | [],_ => [[]]
  | _::_,0 => [[]]
  | x::xs,t+1 => groups xs (t+1) ++ (groups xs t).map (x::·)

theorem size {ds xs : List String} {t : Nat} (m : ds ∈ groups xs t) : ds.length ≤ t := by
  induction xs generalizing ds t with
  | nil => simp [groups] at m; simp [m]
  | cons x xs ih =>
    cases t with
    | zero => simp [groups] at m; simp [m]
    | succ t =>
      rw [groups,List.mem_append] at m
      rcases m with m|m
      · exact ih m
      · obtain ⟨_,h,rfl⟩ := List.mem_map.mp m
        simpa using ih h

theorem enough (xs ds : List String) (t : Nat) (le : ds.length ≤ t) :
    ∃ es, es ∈ groups xs t ∧ ∀ x, x ∈ ds → x ∈ xs → x ∈ es := by
  induction xs generalizing ds t with
  | nil => exact ⟨[],by simp [groups],by simp⟩
  | cons x xs ih =>
    cases t with
    | zero =>
      simp at le
      exact ⟨[],by simp [groups],by simp [le]⟩
    | succ t =>
      by_cases mem : x ∈ ds
      · obtain ⟨es,h,all⟩ := ih (ds.erase x) t (by rw [List.length_erase_of_mem mem]; omega)
        refine ⟨x::es,by rw [groups]; exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨es,h,rfl⟩)),?_⟩
        intro y v m
        by_cases e : y = x
        · exact List.mem_cons.mpr (.inl e)
        exact List.mem_cons_of_mem _ (all y ((List.mem_erase_of_ne e).mpr v)
          ((List.mem_cons.mp m).resolve_left e))
      · obtain ⟨es,h,all⟩ := ih ds (t+1) le
        refine ⟨es,by rw [groups]; exact List.mem_append.mpr (.inl h),?_⟩
        intro y v m
        exact all y v ((List.mem_cons.mp m).resolve_left (fun e => mem (e ▸ v)))

structure Check where
  name : String
  cost : Nat
  depends : List String

structure Case where
  name : String
  decision : String
  readings : List String

structure Work where
  title : String
  sources : List String
  checks : List Check
  cases : List Case
  failures : Nat
  identified : Bool

variable (w : Work)
abbrev I := Fin w.checks.length
abbrev W := Fin w.cases.length
abbrev Selection := I w → Bool

def decision (x : W w) := (w.cases.get x).decision
def value (x : W w) (i : I w) := (w.cases.get x).readings[i.val]?.getD ""
abbrev uses (i : I w) (r : String) := r ∈ w.sources ∧ r ∈ (w.checks.get i).depends

def read (d : Selection w) (x : W w) (i : I w) := if d i then value w x i else ""
def quota := if w.identified then w.failures else w.failures+w.failures

def Works (d : Selection w) :=
  if w.identified then Provenance.Named (read w d) (uses w) (decision w) w.failures
  else Provenance.Exact (Provenance.withRoots (read w d) (uses w) w.failures) (decision w)

theorem required (d : Selection w) :
    Works w d ↔ Provenance.Survives (read w d) (uses w) (decision w) (quota w) := by
  unfold Works quota
  cases w.identified
  · exact Provenance.correction _ _ _ _
  · exact Provenance.erasures _ _ _ _

abbrev Obstacle := W w × W w × List String

def casesOf : List (Obstacle w) :=
  (List.finRange _).flatMap fun x => (List.finRange _).flatMap fun y =>
    if decision w x == decision w y then [] else
      (groups w.sources (quota w)).map fun ds => (x,y,ds)

def covers (d : Selection w) (s : Obstacle w) :=
  (List.finRange _).any fun i => (read w d s.1 i != read w d s.2.1 i) &&
    s.2.2.all (fun r => !decide (uses w i r))

def good (d : Selection w) := (casesOf w).all (covers w d)

theorem hit (d : Selection w) (x y : W w) (ds : List String) :
    covers w d (x,y,ds) = true ↔ ∃ i,
      (∀ r, r ∈ ds → ¬ uses w i r) ∧ read w d x i ≠ read w d y i := by
  simp only [covers,List.any_eq_true,Counting.all_fin,true_and,Bool.and_eq_true,
    bne_iff_ne,List.all_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  exact exists_congr fun _ => and_comm

end Delegation.Contamination
