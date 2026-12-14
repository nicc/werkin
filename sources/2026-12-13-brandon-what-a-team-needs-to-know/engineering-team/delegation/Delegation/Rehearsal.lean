import Delegation.Memory

/-!
Turning a one-off discussion into an incrementally maintainable record.
Each next private view must be determined by the public event and one
current private view. The supplier may depend on both the event and
the recipient. No bound on local computation is imposed.
-/
namespace Delegation.Rehearsal

variable {S I V M E : Type}

abbrev Talk (S I M : Type) := Nat → I → S → M

def EqualThrough (p : Talk S I M) (t : Nat) (x y : S) :=
  ∀ r, r < t → ∀ i, p r i x = p r i y

def Local (v : I → S → V) (p : Talk S I M) (d : Nat) :=
  ∀ r, r < d → ∀ i x y, v i x = v i y → EqualThrough p r x y → p r i x = p r i y

def Tracks (step : S → E → S) (v : I → S → V) :=
  ∀ e j, ∃ i, ∀ x y, v i x = v i y → v j (step x e) = v j (step y e)

def Supplies (step : S → E → S) (v : I → S → V) (es : List E) (i j : I) :=
  ∀ x y, v i x = v i y → v j (es.foldl step x) = v j (es.foldl step y)

variable {step : S → E → S} {v : I → S → V} {p : Talk S I M} {t d : Nat} {x y : S}

theorem supplier (env : Tracks step v) (es : List E) (j : I) :
    ∃ i, Supplies step v es i j := by
  induction es with
  | nil => exact ⟨j,fun _ _ eq => eq⟩
  | cons e es ih =>
    obtain ⟨k,prior⟩ := ih
    obtain ⟨i,current⟩ := env e k
    exact ⟨i,fun a b eq => prior _ _ (current a b eq)⟩

noncomputable def rehearse (step : S → E → S) (v : I → S → V) (p : Talk S I M) :
    Talk S I (List E → I → Option M) := by
  classical
  exact fun t i x es j => if Supplies step v es i j then
    some (p t j (es.foldl step x)) else none

def Future (step : S → E → S) (p : Talk S I M) (t : Nat) (x y : S) :=
  ∀ es : List E, EqualThrough p t (es.foldl step x) (es.foldl step y)

theorem exact_record (env : Tracks step v) :
    EqualThrough (rehearse step v p) t x y ↔ Future step p t x y := by
  constructor
  · intro eq es r lt j
    obtain ⟨i,h⟩ := supplier env es j
    simpa [rehearse,h] using congrFun (congrFun (eq r lt i) es) j
  · intro eq r lt i
    funext es j
    simp only [rehearse,eq es r lt j]

theorem allowed (env : Tracks step v) (loc : Local v p d) :
    Local v (rehearse step v p) d := by
  intro r lt i a b h eq
  funext es j
  by_cases supply : Supplies step v es i j
  · have response := loc r lt j _ _ (supply a b h) ((exact_record env).mp eq es)
    simp [rehearse,supply,response]
  · simp [rehearse,supply]

def Stable (step : S → E → S) (p : Talk S I M) (t : Nat) :=
  ∀ x y, EqualThrough p t x y → ∀ e, EqualThrough p t (step x e) (step y e)

def Refines {N : Type} (q : Talk S I N) (p : Talk S I M) (t : Nat) :=
  ∀ x y, EqualThrough q t x y → EqualThrough p t x y

theorem stable (env : Tracks step v) (p : Talk S I M) (t : Nat) :
    Stable step (rehearse step v p) t := by
  intro x y eq e
  exact (exact_record env).mpr fun es => (exact_record env).mp eq (e::es)

theorem now (env : Tracks step v) (p : Talk S I M) (t : Nat) :
    Refines (rehearse step v p) p t :=
  fun _ _ eq => (exact_record env).mp eq []

theorem cheapest {N : Type} {q : Talk S I N} (env : Tracks step v)
    (fresh : Stable step q t) (finer : Refines q p t) :
    Refines q (rehearse step v p) t := by
  intro a b eq
  apply (exact_record env).mpr
  intro es
  induction es generalizing a b with
  | nil => exact finer _ _ eq
  | cons e es ih => exact ih _ _ (fresh a b eq e)

/-- Every prefix becomes maintainable. If only the final record had
that property before, the terminal information remains unchanged. -/
theorem normalize (env : Tracks step v) (loc : Local v p d) (fresh : Stable step p d) :
    ∃ (N : Type) (q : Talk S I N), Local v q d ∧ (∀ t, Stable step q t) ∧
      Refines q p d ∧ Refines p q d :=
  ⟨_,_,allowed env loc,stable env p,now env p d,cheapest env fresh (fun _ _ eq => eq)⟩

end Delegation.Rehearsal
