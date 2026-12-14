import Delegation.Mux

/-!
The two jobs in one cycle each credit one unit to each account.
An arbitrary controller can change the reporting rule on every cycle.
The second job receives only the report. Its own handoff is constant.
-/
namespace Delegation.Mux

abbrev Stock := Bool → Nat

structure Team (M Z : Type) where
  triagePlan : M → Policy
  send : M → Case → Z
  checkPlan : M → Z → Policy
  update : M → Z → M

variable {M Z : Type} (a : Team M Z)

def bill (m : M) (x : Case) (v i : Bool) :=
  toll x i (a.triagePlan m) + toll (repeatCase v) i (a.checkPlan m (a.send m x))

def after (m : M) (x : Case) (v : Bool) (s : Stock) : Stock :=
  fun i => s i + 2 - bill a m x v i

def Safe : Nat → M → Stock → Prop
  | 0,_,_ => True
  | n+1,m,s =>
    (∀ x, Correct (a.triagePlan m) x) ∧
    ∀ x, (∀ i, toll x i (a.triagePlan m) ≤ s i + 1) ∧
      (∀ v, Correct (a.checkPlan m (a.send m x)) (repeatCase v)) ∧
      ∀ v, (∀ i, bill a m x v i ≤ s i + 2) ∧
        Safe n (a.update m (a.send m x)) (after a m x v s)

def Hides (report : Case → Z) :=
  ∃ x y, x.route = false ∧ y.route = true ∧ report x = report y

def LosesRoute := ∀ m, Hides (a.send m)
def VerdictOnly := ∀ m x y, value x = value y → a.send m x = a.send m y

theorem result_hides (limited : VerdictOnly a) : LosesRoute a := fun m =>
  ⟨⟨false,false,false⟩,⟨true,false,false⟩,rfl,rfl,limited m _ _ rfl⟩

variable {n : Nat} {m : M} {s t : Stock}

theorem limit (blind : LosesRoute a)
    (left : Safe a n m s) (right : Safe a n m t) :
    n ≤ s false / 2 + t true / 2 := by
  induction n generalizing m s t with
  | zero => omega
  | succ n ih =>
    obtain ⟨x,y,l,r,eq⟩ := blind m
    have first := forced left.1 x
    have second := forced right.1 y
    rw [l] at first
    rw [r] at second
    obtain ⟨fit₁,rest₁⟩ := (left.2 x).2.2 false
    obtain ⟨fit₂,rest₂⟩ := (right.2 y).2.2 false
    rw [eq] at rest₁
    have h := ih rest₁ rest₂
    obtain ⟨i,charge⟩ := needed (right.2 y).2.1 false
    have low := fit₁ false
    have high := fit₂ true
    simp only [after,bill,eq] at h low high
    cases i <;> omega

theorem finite (blind : LosesRoute a) (s : Stock) (m : M) :
    ¬ Safe a (s false / 2 + s true / 2 + 1) m s :=
  fun ok => Nat.not_succ_le_self _ (limit a blind ok ok)

theorem must_tell (ok : Safe a (n+1) m (fun _ => 1)) :
    ¬ Hides (a.send m) := by
  rintro ⟨x,y,l,r,eq⟩
  have first := forced ok.1 x
  have second := forced ok.1 y
  rw [l] at first
  rw [r] at second
  have low := ((ok.2 x).2.2 false).1 false
  have high := ((ok.2 y).2.2 false).1 true
  obtain ⟨i,charge⟩ := needed (ok.2 y).2.1 false
  simp only [bill,eq] at low high
  cases i <;> omega

def balance (z : Case → Z) (route : Z → Bool) : Team Unit Z where
  triagePlan _ := triage
  send _ := z
  checkPlan _ b := ask (!(route b))
  update _ _ := ()

theorem sufficient {z : Case → Z} {route : Z → Bool} (decodes : ∀ w, route (z w) = w.route)
    (n : Nat) (s : Stock) (reserve : ∀ i, 1 ≤ s i) : Safe (balance z route) n () s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    refine ⟨triage_ok,?_⟩
    intro x
    refine ⟨?_,check_ok _,?_⟩
    · intro i
      change toll x i triage ≤ _
      rw [triage_cost]
      have := reserve i
      split <;> omega
    intro v
    have paid (i : Bool) : bill (balance z route) () x v i = 2 := by
      simp only [bill,balance,triage_cost,check_cost,decodes]
      cases i <;> cases x.route <;> decide
    refine ⟨fun i => by rw [paid]; omega,ih _ ?_⟩
    intro i
    rw [after,paid,Nat.add_sub_cancel]
    exact reserve i

theorem interface (z : Case → Z) :
    (∃ M : Type, ∃ a : Team M Z, ∃ m, a.send m = z ∧
      ∀ n, Safe a n m (fun _ => 1)) ↔ ¬ Hides z := by
  constructor
  · rintro ⟨M,a,m,rfl,ok⟩
    exact must_tell a (ok 1)
  · classical
    intro good
    let f := fun u => decide (∃ x, x.route = true ∧ z x = u)
    have decode (w : Case) : f (z w) = w.route := by
      cases e : w.route
      · have h : ¬ ∃ x, x.route = true ∧ z x = z w := by
          rintro ⟨x,eq,h⟩
          exact good ⟨w,x,e,eq,h.symm⟩
        exact decide_eq_false h
      · exact decide_eq_true (show ∃ x, x.route = true ∧ z x = z w from ⟨w,e,rfl⟩)
    exact ⟨Unit,balance z f,(),rfl,fun n => sufficient decode n _ (fun _ => Nat.le_refl _)⟩

theorem split : (∀ n, Safe (balance Case.route id) n () (fun _ => 1)) ∧
    (∀ {M Z : Type} (a : Team M Z), VerdictOnly a → ∀ m, ¬ Safe a 1 m (fun _ => 1)) :=
  ⟨fun n => sufficient (z := Case.route) (route := id) (fun _ => rfl) n _ (fun _ => Nat.le_refl _),
    fun a h m => finite a (result_hides a h) _ m⟩

end Delegation.Mux
