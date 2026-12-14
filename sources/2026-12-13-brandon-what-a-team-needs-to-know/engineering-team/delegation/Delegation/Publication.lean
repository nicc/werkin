import Delegation.Exposure

/-!
An exact public discussion compiler. The protocol may choose any
nonempty subset of the most informed speakers on a progressing round.
A tie can be settled before reading any private flags.
-/
namespace Delegation.First

variable {I M : Type} {s : Staff I} {p : Protocol I M} {n d t : Nat}

theorem induction_bound (loc : Local s p d) (priv : Private s p n d)
    (le : t ≤ d) : Blind s p t (through s n t) := by
  induction t with
  | zero => exact fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ t ih =>
    exact one_round loc priv (ih (by omega)) le (advance s n _)
      (within s n (t+1)) (holes s n _)

/-- Every legal public discussion factors through the greedy prefix result.
This is a statement about the entire transcript at every round count. -/
theorem most_informative (loc : Local s p d) (priv : Private s p n d) (le : t ≤ d)
    {x y : Run} (eq : first (through s n t) x = first (through s n t) y) :
    Same s p t x y := by
  have maxn := within s n t
  by_cases a : first (through s n t) x = through s n t
  · exact induction_bound loc priv le _ _ (none_iff.mp a) (none_iff.mp (eq.symm.trans a))
  rw [truncate maxn x,truncate maxn y] at eq
  rw [truncate maxn x] at a
  have final : first n x = first n y := by omega
  exact fun r h => priv _ _ final r (Nat.lt_of_lt_of_le h le)

theorem necessary (loc : Local s p d) (priv : Private s p n d) (done : Solves s p n d) :
    through s n d = n :=
  Nat.le_antisymm (within s n d) (bound done (induction_bound loc priv (Nat.le_refl _)))

variable (s : Staff I) (n : Nat)

abbrev Pick (I : Type) := Nat → I → Bool

def Qualified (f : Pick I) :=
  (∀ t i, i ∈ s.people → f t i = true →
    Has (s.view i) (through s n t) (through s n (t+1))) ∧
  (∀ t, through s n t < through s n (t+1) → ∃ i, i ∈ s.people ∧ f t i = true)

def leaders : Pick I :=
  fun t i => decide (spanEnd n (through s n t) (s.view i) = through s n (t+1))

theorem leaders_ok : Qualified s n (leaders s n) := by
  constructor
  · intro t i _ h
    have eq := of_decide_eq_true h
    rw [← eq]
    exact span_covers _ _ _
  · intro t h
    obtain ⟨i,m,a⟩ := best s n _ h
    exact ⟨i,m,decide_eq_true a⟩

def publish (f : Pick I) : Protocol I Nat :=
  fun t i x => if f t i then first (through s n (t+1)) x else 0

variable {s n} {f : Pick I}

theorem read (okf : Qualified s n f) {x y : Run} (h : Same s (publish s n f) t x y) :
    first (through s n t) x = first (through s n t) y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases l : through s n t < through s n (t+1)
    · obtain ⟨i,m,a⟩ := okf.2 _ l
      simpa [publish,a] using h t (Nat.lt_succ_self _) i m
    · have e : through s n t = through s n (t+1) :=
        Nat.le_antisymm (advance _ _ _) (Nat.le_of_not_gt l)
      rw [← e]
      exact ih (fun r lt => h r (by omega))

theorem allowed (okf : Qualified s n f) (d : Nat) : Local s (publish s n f) d := by
  intro t _ i m x y v old
  unfold publish
  split
  · rename_i a
    exact extend (advance s n (through s n t)) (read okf old)
      (fun j l h => v j (okf.1 t i m a j l h))
  · rfl

theorem private_record (f : Pick I) (d : Nat) : Private s (publish s n f) n d := by
  intro x y eq t _ i _
  simp [publish,truncate (within s n (t+1)),eq]

theorem achieved (okf : Qualified s n f) (h : through s n d = n) :
    Solves s (publish s n f) n d := by
  intro x y same
  simpa [h] using read okf same

/-- Existence with arbitrary message types is decided by a computation on masks. -/
theorem decide_rounds (s : Staff I) (n d : Nat) :
    (∃ (Z : Type) (a : Protocol I Z), Local s a d ∧ Private s a n d ∧ Solves s a n d) ↔
    through s n d = n := by
  constructor
  · rintro ⟨_,_,loc,priv,done⟩
    exact necessary loc priv done
  · intro h
    exact ⟨Nat,publish s n (leaders s n),allowed (leaders_ok _ _) _,
      private_record _ _,achieved (leaders_ok _ _) h⟩

end Delegation.First
