import Delegation.Provenance

/-! t shared sources can be wrong without warning. To correct the
readings, separate each incompatible pair after deleting the effects of
any 2t sources. For publicly identified bad sources t suffices. -/
namespace Delegation.Provenance

variable {W I O A R : Type}

def withRoots (read : W → I → O) (uses : I → R → Prop) (t : Nat) : Study W I O (List R) where
  clean := read
  allowed _ ds := ds.length ≤ t
  trustworthy ds i := ∀ r, r ∈ ds → ¬ uses i r

def Survives (read : W → I → O) (uses : I → R → Prop) (f : W → A) (n : Nat) :=
  ∀ x y, f x ≠ f y → ∀ ds : List R, ds.length ≤ n →
    ∃ i, (∀ r, r ∈ ds → ¬ uses i r) ∧ read x i ≠ read y i

theorem correction [Nonempty A] [Nonempty O]
    (read : W → I → O) (uses : I → R → Prop) (f : W → A) (t : Nat) :
    Exact (withRoots read uses t) f ↔ Survives read uses f (t+t) := by
  rw [separates]
  constructor
  · intro h x y ne ds l
    obtain ⟨i,a,b,diff⟩ := h x y (ds.take t) (ds.drop t)
      (by simp [withRoots]; omega) (by simp [withRoots]; omega) ne
    refine ⟨i,?_,diff⟩
    intro r m
    rw [← List.take_append_drop t ds] at m
    exact (List.mem_append.mp m).elim (a r) (b r)
  · intro h x y ds es a b ne
    change ds.length ≤ t at a
    change es.length ≤ t at b
    obtain ⟨i,u,diff⟩ := h x y ne (ds++es) (by simp; omega)
    exact ⟨i,fun r m => u _ (List.mem_append.mpr (.inl m)),
      fun r m => u _ (List.mem_append.mpr (.inr m)),diff⟩

def Named (read : W → I → O) (uses : I → R → Prop) (f : W → A) (t : Nat) :=
  ∃ decide : List R → (I → O) → A, ∀ x ds o,
    Could (withRoots read uses t) (x,ds) o → decide ds o = f x

theorem erasures [Nonempty A] (read : W → I → O) (uses : I → R → Prop) (f : W → A) (t : Nat) :
    Named read uses f t ↔ Survives read uses f t := by
  classical
  constructor
  · rintro ⟨dec,works⟩ x y ne ds l
    apply Classical.byContradiction
    intro none
    have a := works x ds (read x) ⟨l,fun _ _ => rfl⟩
    have b := works y ds (read x) ⟨l,fun i hi => Eq.symm
      (Classical.byContradiction fun diff => none ⟨i,hi,diff⟩)⟩
    exact ne (a.symm.trans b)
  · intro h
    let valid (ds : List R) (o : I → O) (x : W) := Could (withRoots read uses t) (x,ds) o
    let answer := fun ds o => if a : ∃ w, valid ds o w then f (Classical.choose a)
      else Classical.choice (inferInstance : Nonempty A)
    refine ⟨answer,?_⟩
    intro x ds o obs
    have a : ∃ w, valid ds o w := ⟨x,obs⟩
    have b := Classical.choose_spec a
    simp only [answer,dif_pos a]
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,honest,diff⟩ := h _ _ ne ds obs.1
    exact diff ((b.2 _ honest).trans (obs.2 _ honest).symm)

/-- All clean readings give the same verdict. A check omits a root
when its result can be trusted in spite of that root being wrong. -/
def robust (bypass : I → R → Prop) (t : Nat) :=
  Exact (withRoots (fun w : Bool => fun _ : I => w) (fun i r => ¬ bypass i r) t) id

theorem bypass_iff (bypass : I → R → Prop) (t : Nat) :
    robust bypass t ↔
      ∀ ds : List R, ds.length ≤ t+t → ∃ i, ∀ r, r ∈ ds → bypass i r := by
  classical
  rw [robust,correction]
  constructor
  · intro h ds l
    obtain ⟨i,safe,_⟩ := h false true Bool.false_ne_true ds l
    exact ⟨i,fun r m => Classical.byContradiction (safe r m)⟩
  · intro h x y ne ds l
    obtain ⟨i,a⟩ := h ds l
    exact ⟨i,fun r m fail => fail (a r m),ne⟩

end Delegation.Provenance
