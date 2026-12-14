import Std

/-!
An event E is a reachable decision point in a history, not just the present
physical state. It may carry private memories and the entire preceding trace.
H is what the author of the briefing knew at the last check-in. L is what
the acting participant can see now. Encode the clock in L only if observable.
-/
namespace Delegation

structure Team (E I H L : Type) where
  actor : E → I
  start : E → H
  localView : E → L
  age : E → Nat

variable {E I H L A M N : Type} (t : Team E I H L)

/-- A policy acts solely on actor identity, the standing message and local context. -/
def Can (d : Nat) (msg : H → M) (ok : E → A → Prop) : Prop :=
  ∃ policy : I → M → L → A, ∀ e, t.age e ≤ d →
    ok e (policy (t.actor e) (msg (t.start e)) (t.localView e))

/-- Within each accessible information cell, one action must work for every event. -/
theorem can_iff_common (d : Nat) (msg : H → M) (ok : E → A → Prop) :
    Can t d msg ok ↔
      ∀ i m l, ∃ a, ∀ e, t.age e ≤ d → t.actor e = i → msg (t.start e) = m →
        t.localView e = l → ok e a := by
  constructor
  · rintro ⟨policy, valid⟩ i m l
    refine ⟨policy i m l, ?_⟩
    intro e he hi hm hl
    simpa only [hi, hm, hl] using valid e he
  · intro h
    refine ⟨fun i m l => Classical.choose (h i m l), ?_⟩
    intro e he
    exact Classical.choose_spec (h _ _ _) e he rfl rfl rfl

/-- If the required action is unique we can use a pairwise obstruction. -/
def Exact (d : Nat) (msg : H → M) (q : E → A) : Prop :=
  Can t d msg (fun e a => a = q e)

def Conflict (d : Nat) (q : E → A) (e f : E) : Prop :=
  t.age e ≤ d ∧ t.age f ≤ d ∧ t.actor e = t.actor f ∧
    t.localView e = t.localView f ∧ q e ≠ q f

/-- Treat briefing inputs as vertices. Each conflict induces an edge, possibly a loop. -/
theorem exact_iff_separates [Nonempty A] (d : Nat) (msg : H → M) (q : E → A) :
    Exact t d msg q ↔
      ∀ e f, Conflict t d q e f → msg (t.start e) ≠ msg (t.start f) := by
  constructor
  · rintro ⟨policy, valid⟩ e f ⟨he, hf, hi, hl, hq⟩ hm
    apply hq
    calc
      q e = policy (t.actor e) (msg (t.start e)) (t.localView e) := (valid e he).symm
      _ = policy (t.actor f) (msg (t.start f)) (t.localView f) := by rw [hi, hm, hl]
      _ = q f := valid f hf
  · intro sep
    apply (can_iff_common t d msg (fun e a => a = q e)).mpr
    intro i m l
    by_cases hx : ∃ e, t.age e ≤ d ∧ t.actor e = i ∧ msg (t.start e) = m ∧ t.localView e = l
    · obtain ⟨e, he, hi, hm, hl⟩ := hx
      refine ⟨q e, ?_⟩
      intro f hf fi fm fl
      apply Classical.byContradiction
      intro diff
      exact sep e f ⟨he, hf, hi.trans fi.symm, hl.trans fl.symm, diff⟩ (hm.trans fm.symm)
    · exact ⟨Classical.choice inferInstance, fun e he hi hm hl =>
        (hx ⟨e, he, hi, hm, hl⟩).elim⟩

/-- Even a lossless description of the past cannot separate a future fork
that leaves the worker with the same local information. -/
theorem impossible_iff_fork [Nonempty A] (d : Nat) (q : E → A) :
    (∀ (M : Type) (msg : H → M), ¬ Exact t d msg q) ↔
      ∃ e f, Conflict t d q e f ∧ t.start e = t.start f := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro noFork
    apply bad H id
    apply (exact_iff_separates t d id q).mpr
    exact fun e f h eq => noFork ⟨e, f, h, eq⟩
  · rintro ⟨e, f, h, eq⟩ M msg works
    exact (exact_iff_separates t d msg q).mp works e f h (congrArg msg eq)

/-- A longer interval includes all earlier decisions. -/
theorem shorter {d d' : Nat} {msg : H → M} {ok : E → A → Prop}
    (works : Can t d msg ok) (le : d' ≤ d) : Can t d' msg ok := by
  obtain ⟨p, hp⟩ := works
  exact ⟨p, fun e he => hp e (Nat.le_trans he le)⟩

/-- An extra readable artifact cannot hurt when it can be ignored for free. -/
theorem refine_message {d : Nat} {msg : H → M} {ok : E → A → Prop}
    (works : Can t d msg ok) (richer : H → N) (decode : N → M)
    (law : ∀ h, decode (richer h) = msg h) : Can t d richer ok := by
  obtain ⟨p, hp⟩ := works
  refine ⟨fun i n l => p i (decode n) l, ?_⟩
  intro e he
  simp only [law]
  exact hp e he

/-- A portfolio of candidate readings. Only the selected ones can be used. -/
def bundle {K V : Type} (read : K → H → V) (keep : K → Prop) (h : H) :
    {k // keep k} → V := fun k => read k.val h

/-- Selecting sufficient artifacts is exactly covering the conflict pairs.
For finite data and additive nonnegative costs this gives weighted set cover. -/
theorem exact_iff_cover [Nonempty A] {K V : Type} (d : Nat) (q : E → A)
    (read : K → H → V) (keep : K → Prop) :
    Exact t d (bundle read keep) q ↔
      ∀ e f, Conflict t d q e f →
        ∃ k, keep k ∧ read k (t.start e) ≠ read k (t.start f) := by
  rw [exact_iff_separates]
  constructor
  · intro h e f conflict
    apply Classical.byContradiction
    intro missing
    apply h e f conflict
    funext k
    apply Classical.byContradiction
    intro diff
    exact missing ⟨k.val, k.property, diff⟩
  · intro h e f conflict eq
    obtain ⟨k, hk, diff⟩ := h e f conflict
    exact diff (congrFun eq ⟨k, hk⟩)

end Delegation
