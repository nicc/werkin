import Delegation.Architecture

/-! Exhaustively optimize across all common decisions and installations.
Compare against arbitrary independent readers, including noncanonical
implementations that spend more memory on a given decision. -/
namespace Delegation.Architecture

variable (w : Work)
def fee (d : Installed w) :=
  (((devices w).filter d).map (fun i => (w.artifacts.get i).fee)).sum

def price (d : Installed w) (b : Nat) := fee w d + w.perBit*b

def available (budget : Nat) :=
  ∃ p d b, Runnable w p d b ∧ b ≤ w.maxBits ∧ price w d b ≤ budget

def pass (p : Policy w) :=
  (states w).all fun x => (w.states.get x).allow.contains (p x)

def choices :=
  (Tables.enum [false,true] false (states w)).filter (pass w)

def catalogs := Tables.enum [false,true] false (devices w)

def menus (p : Policy w) : List (Nat × Plan w) :=
  let b := width w p
  if b ≤ w.maxBits then
    ((catalogs w).filter fun d => w.readers.all (inspect w p d)).map
      (fun d => (price w d b,(p,d)))
  else []

def possible := (choices w).flatMap (menus w)
def build := Score.best (possible w)

theorem in_choices (p : Policy w) : p ∈ choices w ↔ Legal w p := by
  have all : p ∈ Tables.enum [false,true] false (states w) :=
    Tables.all_functions _ Counting.all_fin (fun b => by cases b <;> simp) _
  simp only [choices,List.mem_filter,all,true_and]
  simp only [pass,List.all_eq_true,
    states,Counting.all_fin,true_implies,List.contains_iff,Legal]

theorem in_catalogs (d : Installed w) : d ∈ catalogs w :=
  Tables.all_functions _ Counting.all_fin (fun b => by cases b <;> simp) _

theorem option (x : X w) (hr : w.readers ≠ []) (p : Policy w) (d : Installed w) (v : Nat) :
    (v,p,d) ∈ possible w ↔ Runnable w p d (width w p) ∧
      width w p ≤ w.maxBits ∧ price w d (width w p) = v := by
  rw [reduce w p d x hr]
  constructor
  · intro h
    obtain ⟨q,mem,found⟩ := List.mem_flatMap.mp h
    unfold menus at found
    dsimp only at found
    split at found
    · rename_i le
      obtain ⟨a,inA,eq⟩ := List.mem_map.mp found
      obtain ⟨e,rfl,rfl⟩ : price w a (width w q) = v ∧ q = p ∧ a = d := by simpa using eq
      have ready := (List.mem_filter.mp inA).2
      exact ⟨⟨(in_choices w _).mp mem,
        fun r m => (accurate w _ _ r).mp (List.all_eq_true.mp ready r m),Nat.le_refl _⟩,le,e⟩
    · contradiction
  · rintro ⟨⟨ok,readers,_⟩,le,rfl⟩
    refine List.mem_flatMap.mpr ⟨p,(in_choices w p).mpr ok,?_⟩
    simp only [menus,if_pos le]
    exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨in_catalogs w d,
      List.all_eq_true.mpr fun r m => (accurate w _ _ r).mpr (readers r m)⟩,rfl⟩

theorem all_budgets (x : X w) (hr : w.readers ≠ []) (k : Nat) :
    available w k ↔ ∃ v a, build w = some (v,a) ∧ v ≤ k := by
  constructor
  · rintro ⟨p,d,b,ok,fit,cap⟩
    obtain ⟨legal,safe,le⟩ := (reduce w p d x hr b).mp ok
    have can := (reduce w p d x hr (width w p)).mpr ⟨legal,safe,Nat.le_refl _⟩
    obtain ⟨⟨v,z⟩,hit,low⟩ := Score.best_le
      ((option w x hr p d _).mpr ⟨can,Nat.le_trans le fit,rfl⟩)
    have ordered : price w d (width w p) ≤ price w d b :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
    exact ⟨v,z,hit,Nat.le_trans low (Nat.le_trans ordered cap)⟩
  · rintro ⟨v,⟨p,d⟩,hit,le⟩
    have ⟨works,ok,eq⟩ := (option w x hr p d v).mp (Score.best_spec hit).1
    exact ⟨p,d,_,works,ok,eq.symm ▸ le⟩

theorem certified (x : X w) (hr : w.readers ≠ [])
    {v : Nat} {p : Policy w} {d : Installed w} (hit : build w = some (v,p,d)) :
    Runnable w p d (width w p) ∧ width w p ≤ w.maxBits ∧ price w d (width w p) = v ∧
      (∀ k, available w k ↔ v ≤ k) ∧
      ∀ a b, Runnable w p a b → width w p ≤ b := by
  have ⟨works,ok,eq⟩ := (option w x hr p d v).mp (Score.best_spec hit).1
  refine ⟨works,ok,eq,?_,fun a b h => ((reduce w p a x hr b).mp h).2.2⟩
  intro k
  simp [all_budgets w x hr,hit]

theorem no_team (x : X w) (hr : w.readers ≠ []) :
    build w = none ↔ ∀ k, ¬available w k := by
  simp only [all_budgets w x hr]
  constructor
  · rintro h k ⟨v,a,hit,_⟩
    rw [h] at hit
    contradiction
  · intro h
    cases e : build w with
    | none => rfl
    | some r => exact (h r.1 ⟨_,_,e,Nat.le_refl _⟩).elim

end Delegation.Architecture
