import Std

/-!
A certificate assembled from readings with shared causes of error.
A fault pattern can invalidate many readings at once. Compromised
readings may take arbitrary values. No independence or probabilities.
-/
namespace Delegation.Provenance

variable {W I O A D : Type}

structure Study (W I O D : Type) where
  clean : W → I → O
  allowed : W → D → Prop
  trustworthy : D → I → Prop

variable (s : Study W I O D) (ok : W → A → Prop) (f : W → A)

def Could (x : W × D) (r : I → O) :=
  s.allowed x.1 x.2 ∧ ∀ i, s.trustworthy x.2 i → s.clean x.1 i = r i

def Compatible (x y : W × D) :=
  ∀ i, s.trustworthy x.2 i → s.trustworthy y.2 i → s.clean x.1 i = s.clean y.1 i

def Coherent (T : W × D → Prop) :=
  (∀ x, T x → s.allowed x.1 x.2) ∧
  ∀ x y, T x → T y → Compatible s x y

def Possible :=
  ∃ decode : (I → O) → A, ∀ x r, Could s x r → ok x.1 (decode r)

theorem reports (r : I → O) : Coherent s (fun x => Could s x r) :=
  ⟨fun _ h => h.1,fun _ _ a b i u v => (a.2 i u).trans (b.2 i v).symm⟩

theorem combine [Nonempty O] {T : W × D → Prop} (h : Coherent s T) :
    ∃ r, ∀ x, T x → Could s x r := by
  classical
  let need (i : I) := ∃ y, T y ∧ s.trustworthy y.2 i
  let r (i : I) := if a : need i then s.clean (Classical.choose a).1 i
    else Classical.choice (inferInstance : Nonempty O)
  refine ⟨r,fun x hx => ⟨h.1 _ hx,?_⟩⟩
  intro i hit
  have a : need i := ⟨x,hx,hit⟩
  have b := Classical.choose_spec a
  simp only [r,dif_pos a]
  exact h.2 x _ hx b.1 i hit b.2

theorem criterion [Nonempty O] :
    Possible s ok ↔ ∀ T, Coherent s T → ∃ a, ∀ x, T x → ok x.1 a := by
  constructor
  · rintro ⟨dec,valid⟩ T agree
    obtain ⟨r,hr⟩ := combine s agree
    exact ⟨dec r,fun x h => valid x r (hr _ h)⟩
  · intro all
    have h (r : I → O) := all _ (reports s r)
    exact ⟨fun r => Classical.choose (h r),fun x r => Classical.choose_spec (h r) x⟩

def Exact := Possible s (fun w a => a = f w)

theorem separates [Nonempty A] [Nonempty O] :
    Exact s f ↔ ∀ x y d e, s.allowed x d → s.allowed y e → f x ≠ f y →
      ∃ i, s.trustworthy d i ∧ s.trustworthy e i ∧ s.clean x i ≠ s.clean y i := by
  classical
  rw [Exact,criterion]
  constructor
  · intro h x y d e a b ne
    apply Classical.byContradiction
    intro fail
    have c : Compatible s (x,d) (y,e) :=
      fun i l r => Classical.byContradiction fun diff => fail ⟨i,l,r,diff⟩
    let T := fun z => z = (x,d) ∨ z = (y,e)
    have yes : Coherent s T := by
      constructor
      · rintro _ (rfl|rfl)
        · exact a
        · exact b
      · rintro _ _ (rfl|rfl) (rfl|rfl) i m n
        · rfl
        · exact c i m n
        · exact (c i n m).symm
        · rfl
    obtain ⟨_,common⟩ := h _ yes
    exact ne ((common _ (.inl rfl)).symm.trans (common _ (.inr rfl)))
  · intro h T c
    by_cases live : ∃ x, T x
    · obtain ⟨x,hx⟩ := live
      refine ⟨f x.1,?_⟩
      intro y hy
      apply Classical.byContradiction
      intro ne
      obtain ⟨i,left,right,diff⟩ := h _ _ _ _ (c.1 x hx) (c.1 y hy) ne
      exact diff (c.2 _ _ hx hy i left right)
    · exact ⟨Classical.choice inferInstance,fun x hx => (live ⟨x,hx⟩).elim⟩

end Delegation.Provenance
