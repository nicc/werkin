import Delegation.Minimum

/-!
Exact adaptive acquisition on a static hidden case. The planner itself
cannot look at the case. It maintains all still possible cases. Each
probe has a positive integer price. Only one branch runs for a given case.
-/
namespace Delegation.Acquire
open Planner

structure Task (W Q A : Type) where
  actions : List A
  probes : List Q
  ok : W → A → Bool
  read : Q → W → Bool
  extra : Q → Nat

variable {W Q A : Type} (t : Task W Q A)

def fee (q : Q) := t.extra q + 1

/-- Completeness relative to the concrete task rather than the enumerator
requires the lists to cover the types. Duplicates only affect run time. -/
structure Full : Prop where
  acts : ∀ a, a ∈ t.actions
  queries : ∀ q, q ∈ t.probes

def action (w : W) : Plan Q A → A
  | .stop a => a
  | .ask q l r => if t.read q w then action w r else action w l

def price (w : W) : Plan Q A → Nat
  | .stop _ => 0
  | .ask q l r => fee t q + if t.read q w then price w r else price w l

def trace (w : W) : Plan Q A → List Q
  | .stop _ => []
  | .ask q l r => q :: if t.read q w then trace w r else trace w l

def Works (ws : List W) (b : Nat) (p : Plan Q A) : Prop :=
  ∀ w, w ∈ ws → t.ok w (action t w p) = true ∧ price t w p ≤ b

def branch (ws : List W) (q : Q) (ans : Bool) :=
  ws.filter fun w => t.read q w == ans

theorem in_branch {ws : List W} {q : Q} {ans : Bool} {w : W} :
    w ∈ branch t ws q ans ↔ w ∈ ws ∧ t.read q w = ans := by
  simp [branch]

/-- Discard a test if it cannot split the current candidate set. -/
def divides (ws : List W) (q : Q) : Bool :=
  ws.any (fun w => !(t.read q w)) && ws.any (t.read q)

def game : Game (List W × Nat) Q A where
  terminal s := t.actions.filter (fun a => s.1.all fun w => t.ok w a)
  moves s := t.probes.filter (fun q => decide (fee t q ≤ s.2) && divides t s.1 q)
  next s q v := (branch t s.1 q v, s.2 - fee t q)

theorem terminal_iff {ws : List W} {b : Nat} {a : A} :
    a ∈ (game t).terminal (ws,b) ↔ a ∈ t.actions ∧ ∀ w, w ∈ ws → t.ok w a = true := by
  simp [game,List.all_eq_true]

theorem move_iff {ws : List W} {b : Nat} {q : Q} :
    q ∈ (game t).moves (ws,b) ↔ q ∈ t.probes ∧ fee t q ≤ b ∧ divides t ws q = true := by
  simp [game]

theorem valid_works {ws : List W} {b : Nat} {p : Plan Q A}
    (h : Valid (game t) (ws,b) p) : Works t ws b p := by
  induction p generalizing ws b with
  | stop a =>
    exact fun w hw => ⟨((terminal_iff t).mp h).2 w hw,Nat.zero_le _⟩
  | ask q l r ihl ihr =>
    obtain ⟨move,hl,hr⟩ := h
    have le := ((move_iff t).mp move).2.1
    intro w hw
    cases ans : t.read q w with
    | false =>
      obtain ⟨ok,lt⟩ := ihl (ws := branch t ws q false) (b := b - fee t q) hl w
        ((in_branch t).mpr ⟨hw,ans⟩)
      simp only [action,price,ans,Bool.false_eq_true,if_false]
      exact ⟨ok, by omega⟩
    | true =>
      obtain ⟨ok,lt⟩ := ihr (ws := branch t ws q true) (b := b - fee t q) hr w
        ((in_branch t).mpr ⟨hw,ans⟩)
      simp only [action,price,ans,if_true]
      exact ⟨ok, by omega⟩

theorem restrict_no {ws : List W} {b : Nat} {q : Q} {l r : Plan Q A}
    (h : Works t ws b (.ask q l r)) :
    Works t (branch t ws q false) (b - fee t q) l := by
  intro w hw
  obtain ⟨mem,ans⟩ := (in_branch t).mp hw
  have pair := h w mem
  simp [action,price,ans] at pair
  exact ⟨pair.1,by omega⟩

theorem restrict_yes {ws : List W} {b : Nat} {q : Q} {l r : Plan Q A}
    (h : Works t ws b (.ask q l r)) :
    Works t (branch t ws q true) (b - fee t q) r := by
  intro w hw
  obtain ⟨mem,ans⟩ := (in_branch t).mp hw
  have pair := h w mem
  simp [action,price,ans] at pair
  exact ⟨pair.1,by omega⟩

theorem uniform_of_no_split {ws : List W} {q : Q}
    (h : divides t ws q ≠ true) : ∃ v, ∀ w, w ∈ ws → t.read q w = v := by
  by_cases has : ∃ w, w ∈ ws ∧ t.read q w = true
  · refine ⟨true, ?_⟩
    intro w hw
    cases e : t.read q w with
    | true => rfl
    | false =>
      apply False.elim
      apply h
      exact Bool.and_eq_true_iff.mpr
        ⟨List.any_eq_true.mpr ⟨w,hw,by simp [e]⟩, List.any_eq_true.mpr has⟩
  · refine ⟨false, ?_⟩
    intro w hw
    cases e : t.read q w with
    | false => rfl
    | true => exact (has ⟨w, hw, e⟩).elim

/-- Arbitrary valid decision trees may repeat tests or hide long branches
on impossible answers. Normalize them existentially to a tree that
strictly splits at every query and has syntactic depth ≤ budget. -/
theorem prune (full : Full t) {ws : List W} {b : Nat} {p : Plan Q A}
    (h : Works t ws b p) : ∃ p', Fits (game t) (ws,b) b p' ∧
      ∀ w, w ∈ ws → action t w p' = action t w p ∧
        (trace t w p').Sublist (trace t w p) := by
  induction p generalizing ws b with
  | stop a =>
    exact ⟨.stop a, ⟨(terminal_iff t).mpr
      ⟨full.acts a, fun w hw => (h w hw).1⟩, Nat.zero_le _⟩,fun _ _ => ⟨rfl, List.Sublist.refl _⟩⟩
  | ask q l r ihl ihr =>
    by_cases split : divides t ws q = true
    · have le : fee t q ≤ b := by
        obtain ⟨w,mem,ans⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp split).2
        have lt := (h w mem).2
        simp [price, ans] at lt
        omega
      obtain ⟨l',⟨lv,lh⟩,ls⟩ := ihl (restrict_no t h)
      obtain ⟨r',⟨rv,rh⟩,rs⟩ := ihr (restrict_yes t h)
      refine ⟨.ask q l' r', ⟨?_, ?_⟩, ?_⟩
      · exact ⟨(move_iff t).mpr ⟨full.queries q,le,split⟩,lv,rv⟩
      · simp only [height]
        have pos : 0 < fee t q := Nat.zero_lt_succ _
        omega
      · intro w mem
        cases ans : t.read q w
        · obtain ⟨eq,sub⟩ := ls w ((in_branch t).mpr ⟨mem,ans⟩)
          simp [action,trace,ans,eq,sub]
        · obtain ⟨eq,sub⟩ := rs w ((in_branch t).mpr ⟨mem,ans⟩)
          simp [action,trace,ans,eq,sub]
    · obtain ⟨v, uniform⟩ := uniform_of_no_split t split
      cases v
      · have sub : Works t ws b l := by
          intro w mem
          have pair := h w mem
          simp [action,price,uniform w mem] at pair
          exact ⟨pair.1,by omega⟩
        obtain ⟨p',valid,ih⟩ := ihl sub
        refine ⟨p',valid,?_⟩
        intro w mem
        obtain ⟨eq,less⟩ := ih w mem
        simp only [action,trace,uniform w mem,Bool.false_eq_true,if_false]
        exact ⟨eq,less.cons _⟩
      · have sub : Works t ws b r := by
          intro w mem
          have pair := h w mem
          simp [action,price,uniform w mem] at pair
          exact ⟨pair.1,by omega⟩
        obtain ⟨p',valid,ih⟩ := ihr sub
        refine ⟨p',valid,?_⟩
        intro w mem
        obtain ⟨eq,less⟩ := ih w mem
        simp only [action,trace,uniform w mem,if_true]
        exact ⟨eq,less.cons _⟩

theorem normalize (full : Full t) {ws : List W} {b : Nat} {p : Plan Q A}
    (h : Works t ws b p) : Solvable (game t) (ws,b) b := by
  obtain ⟨p',valid,_⟩ := prune t full h
  exact ⟨p',valid⟩

theorem solvable_iff (full : Full t) (ws : List W) (b : Nat) :
    Solvable (game t) (ws,b) b ↔ ∃ p, Works t ws b p := by
  exact ⟨fun ⟨p,h⟩ => ⟨p,valid_works t h.1⟩, fun ⟨_,h⟩ => normalize t full h⟩

def synth (ws : List W) (cap : Nat) :=
  optimize (game t) (fun b => (ws,b)) id cap

/-- No adaptive reading strategy, even one outside the normalized search
grammar, achieves a smaller worst-case charge on the modeled worlds. -/
theorem optimal (full : Full t) {ws : List W} {cap k : Nat} {p : Plan Q A}
    (got : synth t ws cap = some (k,p)) :
    k ≤ cap ∧ Works t ws k p ∧ ∀ j, j < k → ∀ alt, ¬ Works t ws j alt := by
  obtain ⟨le,feas,lower⟩ := optimize_minimal got
  exact ⟨le,valid_works t feas.1,fun j lt alt work => lower j lt (normalize t full work)⟩

theorem impossible (full : Full t) (ws : List W) (cap : Nat) :
    synth t ws cap = none ↔ ¬ ∃ p, Works t ws cap p := by
  rw [synth,optimize_none]
  constructor
  · exact fun fail ⟨_,h⟩ => fail cap (Nat.le_refl _) (normalize t full h)
  · rintro fail j le ⟨p,hp⟩
    apply fail
    have h := valid_works t hp.1
    exact ⟨p,fun w hw => ⟨(h w hw).1,Nat.le_trans (h w hw).2 le⟩⟩

end Delegation.Acquire
