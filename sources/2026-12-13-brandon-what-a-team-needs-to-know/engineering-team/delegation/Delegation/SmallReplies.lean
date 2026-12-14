import Delegation.Rehearsal

/-! The potentially infinite table of hypothetical replies can, for
Boolean local evidence, be sent with one bit. This is an existence
result. Computing the local rule efficiently is a separate question. -/
namespace Delegation.Rehearsal

variable {S I M E : Type} {v : I → S → Bool} {p : Talk S I M}
  {d t : Nat} {x y : S} {step : S → E → S}

def SharesFalse (v : I → S → Bool) (p : Talk S I M) (t : Nat) (i : I) (x : S) :=
  ∃ z, v i z = false ∧ EqualThrough p t x z ∧ p t i x = p t i z

noncomputable def small (v : I → S → Bool) (p : Talk S I M) : Talk S I Bool := by
  classical
  exact fun t i x => decide (SharesFalse v p t i x)

theorem same_label (past : EqualThrough p t x y) {i : I} (eq : p t i x = p t i y) :
    small v p t i x = small v p t i y := by
  have h : SharesFalse v p t i x ↔ SharesFalse v p t i y := by
    constructor
    · rintro ⟨z,f,e,m⟩
      exact ⟨z,f,fun r l j => (past r l j).symm.trans (e r l j),eq.symm.trans m⟩
    · rintro ⟨z,f,e,m⟩
      exact ⟨z,f,fun r l j => (past r l j).trans (e r l j),eq.trans m⟩
  simp [small,h]

theorem marked {i : I} (past : EqualThrough p t x y)
    (h : small v p t i x = small v p t i y)
    (vx : v i x = false) (loc : Local v p d) (lt : t < d) :
    p t i x = p t i y := by
  have one : SharesFalse v p t i x := ⟨x,vx,fun _ _ _ => rfl,rfl⟩
  have two : SharesFalse v p t i y := by
    simpa [small] using h.symm.trans (show small v p t i x = true by simp [small,one])
  obtain ⟨z,vz,eq,msg⟩ := two
  exact (loc t lt i x z (vx.trans vz.symm)
    (fun r l j => (past r l j).trans (eq r l j))).trans msg.symm

theorem compress (loc : Local v p d) (le : t ≤ d) :
    EqualThrough (small v p) t x y ↔ EqualThrough p t x y := by
  constructor
  · intro h
    induction t with
    | zero => intro r l; omega
    | succ t ih =>
      have past := ih (by omega) (fun r l => h r (by omega))
      intro r l i
      by_cases early : r < t
      · exact past r early i
      rw [show r = t by omega]
      have link := h t (by omega) i
      cases a : v i x
      · exact marked past link a loc le
      cases b : v i y
      · exact (marked (fun r l j => (past r l j).symm) link.symm b loc le).symm
      · exact loc t le i x y (a.trans b.symm) past
  · intro h r l i
    exact same_label (fun t lt => h t (by omega)) (h r l i)

theorem compact_allowed (loc : Local v p d) :
    Local v (small v p) d := by
  intro r l i x y h past
  have old := (compress loc (Nat.le_of_lt l)).mp past
  exact same_label old (loc r l i x y h old)

theorem one_bit (env : Tracks step v) (loc : Local v p d) :
    ∃ q : Talk S I Bool, Local v q d ∧
      ∀ t, t ≤ d → ∀ x y, EqualThrough q t x y ↔ Future step p t x y :=
  ⟨_,compact_allowed (allowed env loc),fun _ le _ _ =>
    (compress (allowed env loc) le).trans (exact_record env)⟩

end Delegation.Rehearsal
