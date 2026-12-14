import Delegation.Boot
import Delegation.Context
import Delegation.Assurance

/-!
A finite common policy, private initial views, unbounded public updates,
shared setup fees, a memory cap, and possible bad evidence at handoff.
The input fixes who may read each instrument. Installation enables all
of its permitted readers, who act independently after initialization.
-/
namespace Delegation.Architecture
open Memory Suffix

structure State where
  name : String
  allow : List Bool
  next : List String

structure Artifact where
  name : String
  fee : Nat
  readers : List String
  depends : List String
  values : List String

structure Work where
  title : String
  states : List State
  events : List String
  readers : List String
  sources : List String
  artifacts : List Artifact
  failures : Nat
  identified : Bool
  maxBits : Nat
  perBit : Nat

variable (w : Work)
abbrev X := Fin w.states.length
abbrev E := Fin w.events.length
abbrev I := Fin w.artifacts.length
abbrev Policy := X w → Bool
abbrev Installed := I w → Bool
abbrev Plan := Policy w × Installed w
abbrev Reading := List String × (I w → String)

def states := List.finRange w.states.length
def devices := List.finRange w.artifacts.length

def step (x : X w) (e : E w) : X w :=
  let target := (w.states.get x).next[e.val]?.getD ""
  let i := (w.states.map State.name).idxOf target
  if h : i < w.states.length then ⟨i,h⟩ else x

def machine (p : Policy w) : Machine (X w) (E w) Bool := ⟨step w,p⟩
def catalog : Catalog (X w) (E w) :=
  ⟨states w,List.finRange _,Counting.all_fin,Counting.all_fin⟩

abbrev uses (i : I w) (s : String) := s ∈ w.sources ∧ s ∈ (w.artifacts.get i).depends

def active (d : Installed w) (r : String) (i : I w) :=
  d i && (w.artifacts.get i).readers.contains r

def read (d : Installed w) (r : String) (x : X w) (i : I w) :=
  if active w d r i then (w.artifacts.get i).values[x.val]?.getD "" else ""

def obs (d : Installed w) (r : String) :=
  Boot.observation (read w d r) (uses w) w.failures w.identified

def Legal (p : Policy w) := ∀ x, p x ∈ (w.states.get x).allow

/-- Independent execution semantics. Readers may have different private
initializers and different transition systems. Each uses at most b bits.
Neither the hidden state nor future inputs are passed to the initializer. -/
def Runnable (p : Policy w) (d : Installed w) (b : Nat) :=
  Legal w p ∧ ∀ r, r ∈ w.readers → CommonFuture.Decoder (machine w p) (obs w d r) b

def quota := Boot.quota w.failures w.identified
def reliable (p : Policy w) (d : Installed w) (r : String) :=
  Provenance.Survives (read w d r) (uses w) (response (machine w p)) (quota w)

variable (p : Policy w) (d : Installed w)
def matrixFor := matrix (machine w p) (catalog w)
def relation := cached (machine w p) (catalog w)
def reps := selected (machine w p) (catalog w)
def code (x : X w) := Classes.label (relation w p) x (reps w p)
/-- Structural recurrence keeps the small executable instances reducible
by the kernel without relying on a primitive implementation of logarithm. -/
def register : Nat → Nat
  | 0 => 0
  | n+1 =>
    let b := register n
    if n+1 ≤ 2^b then b else b+1

theorem register_digits (n : Nat) : register n = digits n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have fits := (digits_iff n (digits n)).mp (Nat.le_refl _)
    have bigger := (digits_iff (n+1) (digits (n+1))).mp (Nat.le_refl _)
    have weak := (digits_iff n (digits (n+1))).mpr (by omega)
    rw [register,ih]
    split
    · rename_i le
      exact Nat.le_antisymm weak ((digits_iff _ _).mpr le)
    · rename_i high
      have more : ¬digits (n+1) ≤ digits n := fun le => high ((digits_iff _ _).mp le)
      have up : digits (n+1) ≤ digits n+1 := by
        apply (digits_iff _ _).mpr
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos (digits n)
        omega
      omega

def width := register (reps w p).length

def numbering (x : X w) : Numbering (machine w p) (reps w p).length :=
  Classes.numbering (relation w p) _ _ x (catalog w).allS (cached_correct _ _)

theorem equal (x y : X w) :
    code w p x = code w p y ↔ Equivalent (machine w p) x y :=
  (numbering w p x).same _ _

theorem bits (x : X w) (b : Nat) : Fits (machine w p) b ↔ width w p ≤ b :=
  by rw [width,register_digits,digits_iff,table_number _ (catalog w) x,reps]

theorem reduce (x : X w) (hr : w.readers ≠ []) (b : Nat) :
    Runnable w p d b ↔ Legal w p ∧
      (∀ r, r ∈ w.readers → reliable w p d r) ∧ width w p ≤ b := by
  letI : Nonempty (X w) := ⟨x⟩
  simp only [Runnable,obs,Boot.split,bits w p x,reliable,quota]
  have ⟨r,m⟩ := List.exists_mem_of_ne_nil _ hr
  exact ⟨fun h => ⟨h.1,fun i a => (h.2 i a).1,(h.2 r m).2⟩,
    fun h => ⟨h.1,fun i a => ⟨h.2.1 i a,h.2.2⟩⟩⟩

def unaffected (ds : List String) (i : I w) :=
  ds.all (fun r => !decide (uses w i r))

def separates (r : String) (ds : List String) (x y : X w) :=
  (devices w).any (fun i => unaffected w ds i && (read w d r x i != read w d r y i))

def inspect (r : String) :=
  let link := relation w p
  let faults := Contamination.groups w.sources (quota w)
  (states w).all fun x => (states w).all fun y =>
    link.link x y || faults.all (fun ds => separates w d r ds x y)

theorem free (ds : List String) (i : I w) :
    unaffected w ds i = true ↔ ∀ s, s ∈ ds → ¬ uses w i s := by
  simp only [unaffected,List.all_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]

theorem separates_iff (r : String) (ds : List String) (x y : X w) :
    separates w d r ds x y = true ↔
      ∃ i, (∀ s, s ∈ ds → ¬ uses w i s) ∧ read w d r x i ≠ read w d r y i := by
  simp [separates,devices,Counting.all_fin,free]

theorem accurate (r : String) : inspect w p d r = true ↔ reliable w p d r := by
  simp only [inspect,states,List.all_eq_true,Counting.all_fin,true_implies,
    Bool.or_eq_true,relation,cached_correct,separates_iff]
  constructor
  · intro test x y diff ds le
    obtain ⟨es,m,top⟩ := Contamination.enough w.sources ds _ le
    obtain ⟨i,ok,ne⟩ := (test x y).resolve_left diff es m
    exact ⟨i,fun s ms u => ok s (top s ms u.1) u,ne⟩
  · intro test x y
    by_cases h : Equivalent (machine w p) x y
    · exact .inl h
    · exact .inr fun ds m => test x y h ds (Contamination.size m)

end Delegation.Architecture
