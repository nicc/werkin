import Delegation.Score

/-!
Work can change the world, reveal something, do both, or be illegal.
With each Boolean reply there is a finite list of possible new worlds.
The team knows the public history and the generators of those lists. It
does not know which compatible world it is in. All branches are adversarial.
-/
namespace Delegation.Experiment
open Planner

structure Task (W Q A : Type) where
  actions : List A
  moves : List Q
  ok : W → A → Bool
  after : Q → W → Bool → List W
  extra : Q → Nat

variable {W Q A : Type} (t : Task W Q A)

structure Full : Prop where
  acts : ∀ a, a ∈ t.actions
  steps : ∀ q, q ∈ t.moves

def fee (q : Q) := t.extra q + 1

def live (q : Q) (w : W) := !(t.after q w false).isEmpty || !(t.after q w true).isEmpty

theorem live_iff {q : Q} {w : W} :
    live t q w = true ↔ ∃ b u, u ∈ t.after q w b := by
  have yes (xs : List W) : (!xs.isEmpty) = true ↔ ∃ u, u ∈ xs := by
    cases xs <;> simp
  rw [live,Bool.or_eq_true,yes,yes]
  exact ⟨fun h => h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩),
    fun ⟨b,h⟩ => by cases b; exact .inl h; exact .inr h⟩

/-- A separate semantics for a run from one actual hidden state. An
illegal move is losing, even when it has no possible successor. -/
def Meets (w : W) (d : Nat) : Plan Q A → Prop
  | .stop a => t.ok w a = true
  | .ask q l r => live t q w = true ∧ fee t q ≤ d ∧
    (∀ u, u ∈ t.after q w false → Meets u (d - fee t q) l) ∧
    (∀ u, u ∈ t.after q w true → Meets u (d - fee t q) r)

def Sure (ws : List W) (d : Nat) (p : Plan Q A) := ∀ w, w ∈ ws → Meets t w d p
def Possible (ws : List W) (d : Nat) := ∃ p, Sure t ws d p
def update (ws : List W) (q : Q) (b : Bool) := ws.flatMap fun w => t.after q w b

theorem updated {ws : List W} {q : Q} {b : Bool} {u : W} :
    u ∈ update t ws q b ↔ ∃ w, w ∈ ws ∧ u ∈ t.after q w b := List.mem_flatMap

theorem subset {ws ys : List W} (incl : ys ⊆ ws) {d : Nat} {p : Plan Q A}
    (win : Sure t ws d p) : Sure t ys d p :=
  fun w hw => win w (incl hw)

theorem residual {ws : List W} {d : Nat} {q : Q} {l r : Plan Q A} (nonempty : ws ≠ []) :
    Sure t ws d (.ask q l r) ↔ (∀ w, w ∈ ws → live t q w = true) ∧ fee t q ≤ d ∧
      Sure t (update t ws q false) (d - fee t q) l ∧
      Sure t (update t ws q true) (d - fee t q) r := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ : ∃ w, w ∈ ws := by cases ws <;> simp_all
    refine ⟨fun v hv => (h v hv).1,(h w hw).2.1,?_,?_⟩
    · intro u hu
      obtain ⟨v,hv,k⟩ := (updated t).mp hu
      exact (h v hv).2.2.1 u k
    · intro u hu
      obtain ⟨v,hv,k⟩ := (updated t).mp hu
      exact (h v hv).2.2.2 u k
  · rintro ⟨legal,onTime,left,right⟩ w hw
    exact ⟨legal w hw,onTime,fun u hu => left u ((updated t).mpr ⟨w,hw,hu⟩),
      fun u hu => right u ((updated t).mpr ⟨w,hw,hu⟩)⟩

/-- A belief is represented by a list. Membership alone matters.
Do not require information gain. A necessary experiment can have a
known answer and enable a later observation. -/
def game : Game (List W) Q A where
  terminal ws := t.actions.filter (fun a => ws.all (fun w => t.ok w a))
  moves ws := t.moves.filter (fun q => !ws.isEmpty && ws.all (live t q))
  next := update t

theorem can_stop {ws : List W} {a : A} :
    a ∈ (game t).terminal ws ↔ a ∈ t.actions ∧ ∀ w, w ∈ ws → t.ok w a = true := by
  simp [game,List.all_eq_true]

theorem can_go {ws : List W} {q : Q} :
    q ∈ (game t).moves ws ↔ q ∈ t.moves ∧ ws ≠ [] ∧
      ∀ w, w ∈ ws → live t q w = true := by
  simp [game,List.all_eq_true]

def clock : Score.Rule (List W) Q A where
  leaf _ _ := 0
  fork _ q l r := fee t q + max l r
  monotone _ _ _ _ _ _ hl hr := by omega

def span : Plan Q A → Nat
  | .stop _ => 0
  | .ask q l r => fee t q + max (span l) (span r)

theorem charged (ws : List W) (p : Plan Q A) :
    Score.charge (game t) (clock t) ws p = span t p := by
  induction p generalizing ws with
  | stop a => rfl
  | ask q l r il ir => rw [Score.charge,il,ir]; rfl

theorem height_le (p : Plan Q A) : height p ≤ span t p := by
  induction p with
  | stop => exact Nat.le_refl _
  | ask q l r il ir =>
    rw [height,span,fee]
    omega

theorem sound {ws : List W} {d : Nat} {p : Plan Q A}
    (ok : Valid (game t) ws p) (bound : span t p ≤ d) : Sure t ws d p := by
  induction p generalizing ws d with
  | stop a =>
    exact fun w hw => ((can_stop t).mp ok).2 w hw
  | ask q l r il ir =>
    obtain ⟨move,left,right⟩ := ok
    obtain ⟨_,nonempty,legal⟩ := (can_go t).mp move
    rw [span] at bound
    exact (residual t nonempty).mpr ⟨legal,by omega,il left (by omega),ir right (by omega)⟩

def first : Plan Q A → A
  | .stop a => a
  | .ask _ l _ => first l

/-- A plan has no obligations after an impossible reply. Replace these
syntactic branches by leaves before measuring worst-case time. -/
theorem normalize (all : Full t) {ws : List W} {d : Nat} {p : Plan Q A}
    (ok : Sure t ws d p) : ∃ r, Valid (game t) ws r ∧ span t r ≤ d := by
  induction p generalizing ws d with
  | stop a =>
    exact ⟨.stop a,(can_stop t).mpr ⟨all.acts a,ok⟩,Nat.zero_le _⟩
  | ask q l r il ir =>
    by_cases empty : ws = []
    · exact ⟨.stop (first l),(can_stop t).mpr ⟨all.acts _,by simp [empty]⟩,Nat.zero_le _⟩
    obtain ⟨legal,paid,left,right⟩ := (residual t empty).mp ok
    obtain ⟨l',vl,bl⟩ := il left
    obtain ⟨r',vr,br⟩ := ir right
    exact ⟨.ask q l' r',⟨(can_go t).mpr ⟨all.steps _,empty,legal⟩,vl,vr⟩,
      by rw [span]; omega⟩

theorem exact_reduction (all : Full t) (ws : List W) (d : Nat) :
    Possible t ws d ↔ ∃ p, Valid (game t) ws p ∧ span t p ≤ d :=
  ⟨fun ⟨_,ok⟩ => normalize t all ok, fun ⟨p,h,b⟩ => ⟨p,sound t h b⟩⟩

end Delegation.Experiment
