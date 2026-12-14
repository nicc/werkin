import Delegation.Renewal

/-! For any finite Boolean input decision, after fixing a prefix, the
second round needs exactly the coordinates that can change the result
in that cell. These coordinates can be computed by a truth table. -/
namespace Delegation.Renewal
open Rehearsal First

variable {A M : Type} {n b d : Nat} {F : Run → A} {p : Talk Run (Fin n) M}
  {x y : Run} {i : Nat}

def Uses (n : Nat) (F : Run → A) := ∀ x y, Before n x y → F x = F y

def Essential (b : Nat) (F : Run → A) (x : Run) (i : Nat) :=
  ∃ u v, Before b x u ∧ Before b x v ∧ (∀ j, j ≠ i → u j = v j) ∧ F u ≠ F v

def Reads (n b : Nat) (F : Run → A) (x y : Run) :=
  Before b x y ∧ ∀ i, i < n → Essential b F x i → x i = y i

theorem move (h : Before b x y) (a : Essential b F x i) : Essential b F y i := by
  obtain ⟨u,v,l,r,rest,ne⟩ := a
  exact ⟨u,v,chain (reverse h) l,chain (reverse h) r,rest,ne⟩

theorem decisive (work : Uses n F) (h : Reads n b F x y) : F x = F y := by
  let part (j : Nat) : Run := fun k => if k < j then y k else x k
  have pre (j : Nat) : Before b x (part j) := by
    intro k l
    simp [part,← h.1 k l]
  have a (j : Nat) (hj : j ≤ n) : F x = F (part j) := by
    induction j with
    | zero => simp [part]
    | succ j ih =>
      rw [ih (by omega)]
      have other (k : Nat) (ne : k ≠ j) : part j k = part (j+1) k := by
        simp [part,show k < j+1 ↔ k < j by omega]
      apply Classical.byContradiction
      intro ne
      have e := h.2 j hj ⟨_,_,pre j,pre (j+1),other,ne⟩
      apply ne
      apply congrArg F
      funext k
      by_cases same : k = j
      · simp [part,same,e]
      · exact other k same
  exact (a n (Nat.le_refl _)).trans (work _ _ (fun i l => by simp [part,l]))

noncomputable def ask (n b : Nat) (F : Run → A) : Talk Run (Fin n) Bool := by
  classical
  exact fun r j x => if r = 0 then if j.val < b then x j else false
    else if Essential b F x j.val then x j else false

theorem initial (le : b ≤ n) :
    EqualThrough (ask n b F) 1 x y ↔ Before b x y := by
  constructor
  · intro eq j l
    simpa [ask,l] using eq 0 (by decide) ⟨j,by omega⟩
  · intro h r l j
    rw [show r = 0 by omega]
    by_cases k : j.val < b
    · simp [ask,k,h _ k]
    · simp [ask,k]

theorem honest (le : b ≤ n) (F : Run → A) :
    Rehearsal.Local view (ask n b F) 2 := by
  intro r l j x y e past
  change x j = y j at e
  by_cases z : r = 0
  · simp [ask,z,e]
  have pos : r = 1 := by omega
  subst r
  have pre := (initial le).mp past
  have c : Essential b F x j.val ↔ Essential b F y j.val := ⟨move pre,move (reverse pre)⟩
  by_cases ex : Essential b F x j.val <;> simp [ask,← c,e,ex]

theorem record (le : b ≤ n) :
    EqualThrough (ask n b F) 2 x y ↔ Reads n b F x y := by
  constructor
  · intro eq
    refine ⟨(initial le).mp (fun r l => eq r (by omega)),?_⟩
    intro j lt e
    have right := move ((initial le).mp (fun r l => eq r (by omega))) e
    simpa [ask,e,right] using eq 1 (by decide) ⟨j,lt⟩
  · intro h r l j
    by_cases early : r < 1
    · exact (initial le).mpr h.1 r early j
    rw [show r = 1 by omega]
    have c : Essential b F x j.val ↔ Essential b F y j.val :=
      ⟨move h.1,move (reverse h.1)⟩
    by_cases e : Essential b F x j.val
    · simp [ask,← c,e,h.2 j j.isLt e]
    · simp [ask,← c,e]

def Answers (p : Talk Run (Fin n) M) (F : Run → A) :=
  ∀ x y, EqualThrough p 2 x y → F x = F y

theorem needs (loc : Rehearsal.Local view p 2) (work : Answers p F)
    (form : ∀ x y, EqualThrough p 1 x y ↔ Before b x y) (eq : EqualThrough p 2 x y) :
    Reads n b F x y := by
  have old : EqualThrough p 1 x y := fun r l => eq r (by omega)
  refine ⟨(form x y).mp old,?_⟩
  intro j lt e
  obtain ⟨u,v,l,r,other,ne⟩ := e
  let i : Fin n := ⟨j,lt⟩
  refine one loc (by decide : 1 < 2) i old ⟨u,v,(form _ _).mpr l,(form _ _).mpr r,?_⟩
    (eq 1 (by decide) i)
  intro msg
  apply ne
  apply work
  have uv := (form _ _).mpr (chain (reverse l) r)
  intro t ht k
  by_cases zero : t < 1
  · exact uv t zero k
  rw [show t = 1 by omega]
  by_cases here : k.val = j
  · rw [show k = i from Fin.ext here]; exact msg
  · exact loc _ (by decide) k u v (other _ here) uv

end Delegation.Renewal
