import Delegation.BuildTeam

/-! Verified executable installation. The initializer searches explanations
of one private handoff. Every consistent explanation leads to the same
state code. Then *all* roles use one common transition table. -/
namespace Delegation.Architecture
open Memory

variable (w : Work) (p : Policy w) (d : Installed w) (r : String)

def plausible (ds : List String) (x : X w) (z : Reading w) :=
  (devices w).all (fun i => !(active w d r i && unaffected w ds i) || read w d r x i == z.2 i)

def suspects (z : Reading w) :=
  if w.identified then if z.1.length ≤ w.failures then [z.1] else []
  else Contamination.groups w.sources w.failures

def candidate (z : Reading w) (x : X w) :=
  (suspects w z).any fun ds => plausible w d r ds x z

def initial (z : Reading w) :=
  ((states w).find? (candidate w d r z)).map (code w p)

theorem useful (ds : List String) (x : X w) (z : Reading w) :
    plausible w d r ds x z = true ↔ ∀ i, active w d r i = true →
      (∀ s, s ∈ ds → ¬uses w i s) → read w d r x i = z.2 i := by
  simp only [plausible,devices,List.all_eq_true,Counting.all_fin,true_implies,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,← free]
  apply forall_congr'
  intro i
  cases active w d r i <;> cases unaffected w ds i <;> simp

theorem honest {x : X w} {z : Reading w} (a : obs w d r x z) :
    candidate w d r z x = true := by
  obtain ⟨ds,flag,limit,h⟩ := a
  change ds.length ≤ w.failures at limit
  unfold candidate
  apply List.any_eq_true.mpr
  cases named : w.identified
  · obtain ⟨es,m,top⟩ := Contamination.enough w.sources ds _ limit
    refine ⟨es,by simp [suspects,named,m],(useful _ _ _ _ _ _).mpr ?_⟩
    exact fun i _ free => h i (fun s ms u => free s (top s ms u.1) u)
  · have e : z.1 = ds := by simpa [Boot.notice,named] using flag.symm
    exact ⟨ds,by simp [suspects,named,e,limit],(useful _ _ _ _ _ _).mpr (fun i _ f => h i f)⟩

theorem determined (safe : reliable w p d r) {x y : X w} {z : Reading w}
    (a : obs w d r x z) (b : candidate w d r z y = true) :
    code w p x = code w p y := by
  obtain ⟨ds,flag,limit,h⟩ := a
  change ds.length ≤ w.failures at limit
  obtain ⟨es,mem,pool⟩ := List.any_eq_true.mp b
  have seen := (useful w d r es y z).mp pool
  have both : ∃ fs : List String, fs.length ≤ quota w ∧
      ∀ s, s ∈ ds ∨ s ∈ es → s ∈ fs := by
    cases named : w.identified
    · have l : es.length ≤ w.failures :=
        Contamination.size (xs := w.sources) (by simpa [suspects,named] using mem)
      exact ⟨ds++es,by simp [quota,Boot.quota,named]; omega,
        fun _ u => List.mem_append.mpr u⟩
    · have e : z.1 = ds := by simpa [Boot.notice,named] using flag.symm
      have ee : es = ds := by simpa [suspects,named,e,limit] using mem
      exact ⟨ds,by simpa [quota,Boot.quota,named] using limit,by simp [ee]⟩
  obtain ⟨fs,le,cover⟩ := both
  apply (equal w p x y).mpr
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,f,diff⟩ := safe x y ne fs le
  have on : active w d r i = true := by
    apply Classical.byContradiction
    intro off
    exact diff (by simp [read,off])
  exact diff ((h _ (fun s m => f s (cover _ (.inl m)))).trans
    (seen i on (fun s m => f s (cover _ (.inr m)))).symm)

theorem correct (safe : reliable w p d r) {x : X w} {z : Reading w}
    (a : obs w d r x z) : initial w p d r z = some (code w p x) := by
  unfold initial
  cases e : (states w).find? (candidate w d r z) with
  | none =>
    have bad := List.find?_eq_none.mp e x (Counting.all_fin _)
    exact (bad (honest w d r a)).elim
  | some y =>
    rw [determined w p d r safe a (List.find?_some e)]
    rfl

def run (fallback : X w) : Machine Nat (E w) Bool :=
  via (machine w p) (code w p) (fun i => (reps w p)[i]?.getD fallback)

theorem canonical (s : X w) : Canonical (machine w p) (code w p) (run w p s) :=
  (numbering w p s).optimum (encode := id) (decode := id) (fun _ _ => rfl)

theorem range (s : X w) : code w p s < 2^(width w p) :=
  Nat.lt_of_lt_of_le ((numbering w p s).bound s) (by rw [width,register_digits]; exact (digits_iff _ _).mp (Nat.le_refl _))

/-- The generated code is independent of which reader saw which allowed
corruption, its literal value agrees with fresh encoding after every edit,
and the actions are right on all future event streams. -/
theorem deployed (s : X w) (hr : w.readers ≠ []) {v : Nat}
    (found : build w = some (v,p,d)) (m : r ∈ w.readers)
    {x : X w} {z : Reading w} (a : obs w d r x z) :
    initial w p d r z = some (code w p x) ∧
    code w p x < 2^(width w p) ∧
    response (run w p s) (code w p x) = response (machine w p) x ∧
    ∀ e, (run w p s).advance (code w p x) e = code w p (step w x e) := by
  have h := (certified w s hr found).1
  have safe := ((reduce w p d s hr _).mp h).2.1 r m
  exact ⟨correct w p d r safe a,range w p x,
    canonical_accurate _ (canonical w p s) x,(canonical w p s).2 x⟩

end Delegation.Architecture
