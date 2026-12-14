import Delegation.Conflict

/-!
Separate inherent indistinguishability from insufficient time. Once
every probe could be afforded, a minimal contradiction has at most
as many distinct cases as actions. Tight deadlines change this bound.
-/
namespace Delegation.Conflict
open Acquire Planner

variable {W Q A : Type} (t : Task W Q A)

def allFees := (t.probes.map (fee t)).sum

def Same (qs : List Q) (x y : W) := ∀ q, q ∈ qs → t.read q x = t.read q y

def Consistent (qs : List Q) (ws : List W) :=
  ∀ x, x ∈ ws → ∃ a, ∀ y, y ∈ ws → Same t qs x y → t.ok y a = true

/-- If every remaining observational cell admits a common action,
one read of each remaining query always suffices. -/
theorem survey [Nonempty A] {qs : List Q} {ws : List W} (ok : Consistent t qs ws) :
    ∃ p, Works t ws (qs.map (fee t)).sum p := by
  induction qs generalizing ws with
  | nil =>
    cases ws with
    | nil =>
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨.stop a,by intro w h; contradiction⟩
    | cons w ws =>
      obtain ⟨a,good⟩ := ok w List.mem_cons_self
      exact ⟨.stop a,fun y hy => ⟨good y hy (by simp [Same]),Nat.le_refl _⟩⟩
  | cons q qs ih =>
    have smaller (b : Bool) : Consistent t qs (branch t ws q b) := by
      intro x hx
      obtain ⟨listed,xr⟩ := (in_branch t).mp hx
      obtain ⟨a,ha⟩ := ok x listed
      refine ⟨a,?_⟩
      intro y hy same
      obtain ⟨present,yr⟩ := (in_branch t).mp hy
      apply ha y present
      intro k hk
      rcases List.mem_cons.mp hk with rfl|mem
      · exact xr.trans yr.symm
      · exact same k mem
    obtain ⟨l,no⟩ := ih (smaller false)
    obtain ⟨r,yes⟩ := ih (smaller true)
    refine ⟨.ask q l r,?_⟩
    intro w hw
    rw [List.map_cons,List.sum_cons,action,price]
    cases ans : t.read q w with
    | false =>
      have h := no w ((in_branch t).mpr ⟨hw,ans⟩)
      exact ⟨h.1,Nat.add_le_add_left h.2 _⟩
    | true =>
      have h := yes w ((in_branch t).mpr ⟨hw,ans⟩)
      exact ⟨h.1,Nat.add_le_add_left h.2 _⟩

theorem consistent_of_works (all : Full t) {ws : List W} {b : Nat} {p : Plan Q A}
    (ok : Works t ws b p) : Consistent t t.probes ws := by
  intro x _
  refine ⟨action t x p,?_⟩
  intro y hy same
  rw [(same_path t (x := x) (y := y) (p := p) (fun q _ => same q (all.queries q))).2]
  exact (ok y hy).1

theorem sufficient_time [Nonempty A] (all : Full t) (ws : List W) :
    possible t (allFees t) ws = true ↔ ∃ b p, Works t ws b p := by
  rw [possible_iff all]
  exact ⟨fun ⟨p,ok⟩ => ⟨_,_,ok⟩,fun ⟨_,_,ok⟩ => survey t (consistent_of_works t all ok)⟩

theorem core_blind [Nonempty A] (all : Full t) {ws : List W}
    (bad : Minimal (possible t (allFees t)) ws) :
    ∀ x, x ∈ ws → ∀ y, y ∈ ws → Same t t.probes x y := by
  classical
  intro x hx y hy q hq
  apply Classical.byContradiction
  intro diff
  have solve (b : Bool) (absent : ∃ w, w ∈ ws ∧ t.read q w ≠ b) :
      ∃ p, Works t (branch t ws q b) (allFees t) p := by
    apply (possible_iff all _ _).mp
    apply bad.2
    · intro z hz
      exact ((in_branch t).mp hz).1
    · obtain ⟨w,hw,ne⟩ := absent
      exact ⟨w,hw,fun h => ne ((in_branch t).mp h).2⟩
  have viable (b : Bool) : ∃ p, Works t (branch t ws q b) (allFees t) p := by
    by_cases eq : t.read q x = b
    · exact solve b ⟨y,hy,fun yes => diff (eq.trans yes.symm)⟩
    · exact solve b ⟨x,hx,eq⟩
  have ready : Consistent t t.probes ws := by
    intro u hu
    obtain ⟨p,ok⟩ := viable (t.read q u)
    obtain ⟨a,good⟩ := consistent_of_works t all ok u ((in_branch t).mpr ⟨hu,rfl⟩)
    exact ⟨a,fun v hv same => good v ((in_branch t).mpr ⟨hv,(same q hq).symm⟩) same⟩
  have good := (possible_iff all (allFees t) ws).mpr (survey t ready)
  exact Bool.false_ne_true (bad.1.symm.trans good)

theorem distinct_witness {X Y : Type} (P : X → Y → Prop) {xs : List X} {ys : List Y}
    (clean : xs.Nodup)
    (witness : ∀ x, x ∈ xs → ∃ y, y ∈ ys ∧ P x y ∧ ∀ z, z ∈ xs → z ≠ x → ¬ P z y) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨y,mem,h,_⟩ := witness x List.mem_cons_self
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp clean
    have small : xs.length ≤ (ys.erase y).length := by
      apply ih nd
      intro z hz
      obtain ⟨w,hw,zw,unique⟩ := witness z (List.mem_cons_of_mem _ hz)
      have ne : w ≠ y := by
        intro e
        apply unique x List.mem_cons_self (fun eq => absent (eq.symm ▸ hz))
        exact e.symm ▸ h
      exact ⟨w,(List.mem_erase_of_ne ne).mpr hw,zw,fun u hu => unique u (List.mem_cons_of_mem _ hu)⟩
    rw [List.length_erase_of_mem mem] at small
    have pos : ys.length ≠ 0 := by
      intro eq
      simp [List.length_eq_zero_iff.mp eq] at mem
    rw [List.length_cons]; omega

theorem core_size [Nonempty A] (all : Full t) {ws : List W} (distinct : ws.Nodup)
    (bad : Minimal (possible t (allFees t)) ws) : ws.length ≤ t.actions.length := by
  classical
  have blind := core_blind t all bad
  apply distinct_witness (fun x a => t.ok x a ≠ true) distinct
  intro x hx
  let ys := ws.filter (fun y => decide (y ≠ x))
  have smaller := bad.2 ys (fun _ h => (List.mem_filter.mp h).1) ⟨x,hx,by simp [ys]⟩
  obtain ⟨p,ok⟩ := (possible_iff all _ _).mp smaller
  let a := action t x p
  have yes (y : W) (hy : y ∈ ws) (ne : y ≠ x) : t.ok y a = true := by
    have agree := (same_path t (x := x) (y := y) (p := p)
      (fun q _ => blind x hx y hy q (all.queries q))).2
    unfold a
    rw [agree]
    exact (ok _ (by simp [ys,hy,ne])).1
  refine ⟨a,all.acts _,?_,fun y hy ne no => no (yes y hy ne)⟩
  intro accept
  have good : Works t ws (allFees t) (.stop a) := by
    intro z hz
    refine ⟨?_,Nat.zero_le _⟩
    by_cases eq : z = x
    · exact eq.symm ▸ accept
    · exact yes z hz eq
  have can := (possible_iff all _ _).mpr ⟨_,good⟩
  exact Bool.false_ne_true (bad.1.symm.trans can)

end Delegation.Conflict
