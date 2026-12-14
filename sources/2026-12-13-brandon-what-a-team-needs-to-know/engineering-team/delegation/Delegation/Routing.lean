import Delegation.Allocation
import Delegation.Buckets

/-!
The compulsory job charges one account r units. The reporter reads a
sensor that can include the result of the work, the payer or both.
A fresh event may have any payer and any result. The next assignments
depend only on a compressed report. Its meaning affects throughput.
-/
namespace Delegation.Routing
open Settlement Buckets Pareto Linear

variable {k c : Nat} {V O : Type}

abbrev Event (k : Nat) (V : Type) := Fin k × V

def job (c r f : Nat) (sensor : Event k V → O) :
    Job k (Event k V) (O → Fin c) (Fin c) where
  credit := spread k r
  flexible := f
  charge _ e := focus r e.1
  report h e := h (sensor e)

def box (g : Fin k → Fin c) (r : Nat) (z : Fin c) : Cost k :=
  fun i => cell g z i * r

theorem box_mass (g : Fin k → Fin c) (r : Nat) (z : Fin c) :
    mass (box g r z) = mass (cell g z) * r := Sums.right _ _ _

theorem credit (r f : Nat) (sensor : Event k V → O) :
    mass (job c r f sensor).credit = k*r := by
  change Load.total (List.finRange k) (fun _ => r) = _
  rw [Sums.constant,List.length_finRange]

theorem lower (live : 0 < k) (v : V) (c r f : Nat) (sensor : Event k V → O) :
    Lower (job c r f sensor) (width k c * r) := by
  intro h
  let g := fun i => h (sensor (i,v))
  obtain ⟨j,large⟩ := heavy g live
  refine ⟨(j,v),box g r (g j),?_,?_⟩
  · rw [box_mass]; exact Nat.mul_le_mul_right r large
  intro i
  by_cases e : g i = g j
  · exact ⟨(i,v),e,by simp [box,cell,e,job,focus]⟩
  · exact ⟨(j,v),rfl,by simp [box,cell,e]⟩

theorem balanced (live : 0 < k) (v : V) (pos : 0 < c) (r f : Nat)
    {sensor : Event k V → O} (tag : O → Fin c)
    (can : ∀ w, tag (sensor w) = residue k pos w.1) :
    Sharp (job c r f sensor) (width k c * r) := by
  refine ⟨lower live v _ _ _ _,tag,box (residue k pos) r,?_,?_⟩
  · intro z
    refine ⟨?_,?_⟩
    · intro i
      simp [job,spread,box,cell]; split <;> simp
    · rw [box_mass]; exact Nat.mul_le_mul_right r (Buckets.balanced _ pos _)
  · intro w i
    by_cases eq : w.1 = i
    · subst i
      simp [job,focus,can,box,cell]
    · simp [job,focus,eq]

theorem blind (live : 0 < k) (v : V) (pos : 0 < c) (r f : Nat)
    {sensor : Event k V → O} (same : ∀ i j, sensor (i,v) = sensor (j,v)) :
    Sharp (job c r f sensor) (k*r) := by
  have eq : mass (spread k r) = k*r := credit (c := c) r f sensor
  constructor
  · intro h
    let i : Fin k := ⟨0,live⟩
    refine ⟨(i,v),spread k r,Nat.le_of_eq eq.symm,?_⟩
    intro j
    exact ⟨(j,v),congrArg h (same j i),by simp [job,focus,spread]⟩
  · refine ⟨fun _ => ⟨0,pos⟩,fun _ => spread k r,fun _ =>
      ⟨reflexive _,Nat.le_of_eq eq⟩,?_⟩
    intro w i
    simp [job,focus,spread]; split <;> simp

def openBook (k : Nat) (V : Type) (c r f : Nat) := job c r f (id : Event k V → Event k V)

theorem sharp (live : 0 < k) (v : V) (pos : 0 < c) (r f : Nat) :
    Sharp (openBook k V c r f) (width k c * r) :=
  balanced live v pos r f (fun w => residue k pos w.1) (fun _ => rfl)

theorem stock (live : 0 < k) (v : V) (pos : 0 < c) (r f n : Nat) (x : Cost k) :
    Possible (openBook k V c r f) n x ↔ n * (f + width k c * r - k * r) ≤ mass x := by
  rw [Settlement.exact _ (sharp live v pos r f),openBook,credit]
  rfl

theorem capacity (live : 0 < k) (v : V) (pos : 0 < c) (r f : Nat) (x : Cost k) :
    Lasts (openBook k V c r f) x ↔ f + width k c * r ≤ k*r := by
  rw [threshold _ (sharp live v pos r f),openBook,credit]
  rfl

theorem verdict (live : 0 < k) (v : V) (pos : 0 < c) (r f n : Nat) (x : Cost k) :
    Possible (job c r f (@Prod.snd (Fin k) V)) n x ↔ n*f ≤ mass x := by
  rw [Settlement.exact _ (blind live v pos r f (fun _ _ => rfl)),credit]
  change n * (f + k*r - k*r) ≤ mass x ↔ _
  rw [Nat.add_sub_cancel]

theorem no_verdict (live : 0 < k) (v : V) (pos : 0 < c) (r f : Nat) (x : Cost k) :
    Lasts (job c r f (@Prod.snd (Fin k) V)) x ↔ f = 0 := by
  rw [threshold _ (blind live v pos r f (fun _ _ => rfl)),credit]
  change f + k*r ≤ k*r ↔ f = 0
  omega

end Delegation.Routing
