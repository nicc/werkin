import Delegation.Belief

/-!
Safe history policies for changing, hidden states. Soundness and
completeness are proved against executions in the actual world. A missing
decision is invalid. Unreachable replies impose no operational obligation.
-/
namespace Delegation.Experiment
open Planner Attractor

variable {W Q A : Type} (t : Task W Q A)

def SafeAt : Nat → W → Policy Q A → Prop
  | 0, _, _ => True
  | n+1, w, p =>
    match p [] with
    | none => False
    | some (.inl a) => t.ok w a = true
    | some (.inr q) => live t q w = true ∧
      (∀ u, u ∈ t.after q w false → SafeAt n u (tail p false)) ∧
      (∀ u, u ∈ t.after q w true → SafeAt n u (tail p true))

def Guards (n : Nat) (ws : List W) (p : Policy Q A) :=
  ∀ w, w ∈ ws → SafeAt t n w p

def Always (ws : List W) (p : Policy Q A) := ∀ n, Guards t n ws p

theorem protects {n : Nat} {ws : List W} {p : Policy Q A}
    (valid : Safe (game t) n ws p) : Guards t n ws p := by
  induction n generalizing ws p with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    intro w hw
    rw [SafeAt]
    rcases valid with ⟨a,eq,mem⟩|⟨q,eq,mem,l,r⟩
    · rw [eq]; exact ((can_stop t).mp mem).2 w hw
    · rw [eq]
      exact ⟨((can_go t).mp mem).2.2 w hw,
        fun u hu => ih l u ((updated t).mpr ⟨w,hw,hu⟩),
        fun u hu => ih r u ((updated t).mpr ⟨w,hw,hu⟩)⟩

theorem robust_bound [Nonempty A] (all : Full t) {n : Nat} {ws : List W} {p : Policy Q A}
    (win : Guards t n ws p) : stage (game t) true n ws = true := by
  induction n generalizing ws p with
  | zero => rfl
  | succ n ih =>
    apply (progress _).mpr
    by_cases empty : ws = []
    · obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact .inl ⟨a,(can_stop t).mpr ⟨all.acts _,by simp [empty]⟩⟩
    unfold Guards at win
    cases e : p [] with
    | none =>
      obtain ⟨x,mem⟩ : ∃ x, x ∈ ws := by cases ws <;> simp_all
      have bad := win x mem
      simp [SafeAt,e] at bad
    | some item =>
      cases item with
      | inl a =>
        left
        refine ⟨a,(can_stop t).mpr ⟨all.acts _,?_⟩⟩
        intro w hw
        simpa only [SafeAt,e] using win w hw
      | inr q =>
        have winQ (w : W) (hw : w ∈ ws) : live t q w = true ∧
            (∀ u, u ∈ t.after q w false → SafeAt t n u (tail p false)) ∧
            (∀ u, u ∈ t.after q w true → SafeAt t n u (tail p true)) := by
          simpa only [SafeAt,e] using win w hw
        refine .inr ⟨q,(can_go t).mpr ⟨all.steps _,empty,fun w hw => (winQ w hw).1⟩,?_,?_⟩
        · apply ih (p := tail p false)
          intro u hu
          obtain ⟨w,hw,hu⟩ := (updated t).mp hu
          exact (winQ _ hw).2.1 _ hu
        · apply ih (p := tail p true)
          intro u hu
          obtain ⟨w,hw,hu⟩ := (updated t).mp hu
          exact (winQ _ hw).2.2 _ hu

def governor (size : Nat) (ws : List W) :=
  operate (game t) (sustain (game t) size) ws

/-- If *any* response-history strategy protects for the cutoff number
of rounds, the synthesized strategy protects at all horizons. -/
theorem history_cutoff [Nonempty A] (all : Full t) {worlds : List W}
    (enum : ∀ w, w ∈ worlds) (ws : List W) :
    (∃ p, Guards t (2^worlds.length) ws p) ↔
      Always t ws (governor t (2^worlds.length) ws) := by
  rw [← count worlds]
  constructor
  · rintro ⟨p,good⟩ n
    apply protects
    refine invariant (game t) ?_ (robust_bound t all good) n
    rw [← fixed _ (separates t (complete_tests enum) true)]
    exact fun _ h => h
  · exact fun ok => ⟨_,ok _⟩

theorem decidable_guard [Nonempty A] (all : Full t) {worlds : List W} (enum : ∀ w, w ∈ worlds)
    (ws : List W) :
    (∃ p, Always t ws p) ↔ stage (game t) true (2^worlds.length) ws = true := by
  constructor
  · exact fun ⟨p,win⟩ => robust_bound t all (win _)
  · rw [← count worlds]
    intro possible
    obtain ⟨p,win⟩ := (forever_iff _ (separates t (complete_tests enum) true) ws).mpr possible
    exact ⟨p,fun n => protects t (win n)⟩

end Delegation.Experiment
