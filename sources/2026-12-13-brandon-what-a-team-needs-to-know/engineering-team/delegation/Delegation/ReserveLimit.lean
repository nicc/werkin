import Delegation.ReleaseTeam

/-!
An exact duration for verdict-only shifts. With even balances, the
two final units that would empty a reviewer are usable only on the
very last cross-check. Both accounts cannot be emptied in that step.
-/
namespace Delegation.Mux

def Enough (n x y : Nat) :=
  (n = 0 ∨ (1 ≤ x ∧ 1 ≤ y)) ∧ n ≤ x/2 + y/2 ∧ n ≤ (x-1)/2 + (y-1)/2 + 1

variable {n x y u v : Nat}

theorem earlier (ok : Enough n u v) (left : 1 ≤ x) (right : 1 ≤ y)
    (a : u ≤ x) (b : v ≤ y) (spent : u+2 ≤ x ∨ v+2 ≤ y) :
    Enough (n+1) x y := by
  unfold Enough at *
  omega

theorem decide_next (ok : Enough (n+1) x y) :
    (2 ≤ x ∧ Enough n (x-2) y) ∨ (2 ≤ y ∧ Enough n x (y-2)) := by
  unfold Enough at *
  omega

theorem more (ok : Enough n x y) (l : x ≤ u) (r : y ≤ v) : Enough n u v := by
  unfold Enough at *
  omega

theorem needed_stock {M Z : Type} {a : Team M Z} (blind : LosesRoute a)
    {s t : Stock} {m : M} (left : Safe a n m s) (right : Safe a n m t) :
    Enough n (s false) (t true) := by
  induction n generalizing m s t with
  | zero => unfold Enough; omega
  | succ n ih =>
    obtain ⟨x,y,l,r,eq⟩ := blind m
    have first := forced left.1 x
    have second := forced right.1 y
    rw [l] at first
    rw [r] at second
    have inL := (left.2 x).1 false
    have inR := (right.2 y).1 true
    obtain ⟨fit₁,rest₁⟩ := (left.2 x).2.2 false
    obtain ⟨fit₂,rest₂⟩ := (right.2 y).2.2 false
    rw [eq] at rest₁
    have good := ih rest₁ rest₂
    obtain ⟨i,charge⟩ := needed (right.2 y).2.1 false
    have low := fit₁ false
    have high := fit₂ true
    simp only [after,bill,eq] at good low high
    apply earlier good (by omega) (by omega) (by omega) (by omega)
    cases i <;> omega

def alternate : Team (List Bool) Unit where
  triagePlan _ := triage
  send _ _ := ()
  checkPlan m _ := ask (m.headD false)
  update m _ := m.tail

theorem extend {m : List Bool} {s : Stock} (i : Bool)
    (has : ∀ j, 1 ≤ s j) (reserve : 2 ≤ s i)
    (ok : ∀ t, (∀ j, s j - (if j = i then 2 else 0) ≤ t j) → Safe alternate n m t) :
    Safe alternate (n+1) (i::m) s := by
  refine ⟨triage_ok,?_⟩
  intro x
  refine ⟨?_,check_ok i,?_⟩
  · intro j
    change toll x j triage ≤ s j + 1
    rw [triage_cost]
    have := has j
    split <;> omega
  intro b
  have bill_eq (j : Bool) : bill alternate (i::m) x b j =
      (if j = x.route then 2 else 0) + (if j = i then 2 else 0) := by
    change toll x j triage + toll (repeatCase b) j (ask i) = _
    rw [triage_cost,check_cost]
  refine ⟨?_,ok _ ?_⟩
  · intro j
    rw [bill_eq]
    by_cases e : j = i
    · subst j; split <;> simp <;> omega
    · rw [if_neg e]; split <;> omega
  · intro j
    rw [after,bill_eq]
    split <;> split <;> omega

theorem construct (x y : Nat) (ok : Enough n x y) :
    ∃ m, ∀ s : Stock, x ≤ s false → y ≤ s true → Safe alternate n m s := by
  induction n generalizing x y with
  | zero => exact ⟨[],fun _ _ _ => trivial⟩
  | succ n ih =>
    have pos : 1 ≤ x ∧ 1 ≤ y := ok.1.resolve_left (by omega)
    rcases decide_next ok with ⟨fit,small⟩|⟨fit,small⟩
    · obtain ⟨m,valid⟩ := ih _ _ small
      refine ⟨false::m,?_⟩
      intro s l r
      apply extend false (fun j => by cases j <;> omega) (by omega)
      intro t le
      have a := le false
      have b := le true
      simp at a b
      exact valid _ (by omega) (by omega)
    · obtain ⟨m,valid⟩ := ih _ _ small
      refine ⟨true::m,?_⟩
      intro s l r
      apply extend true (fun j => by cases j <;> omega) (by omega)
      intro t le
      have a := le false
      have b := le true
      simp at a b
      exact valid _ (by omega) (by omega)

theorem blind_exact (s : Stock) (n : Nat) :
    (∃ M Z : Type, ∃ a : Team M Z, ∃ m, LosesRoute a ∧ Safe a n m s) ↔
      Enough n (s false) (s true) := by
  constructor
  · rintro ⟨M,Z,a,m,h,ok⟩
    exact needed_stock h ok ok
  · intro ok
    obtain ⟨m,works⟩ := construct _ _ ok
    exact ⟨_,_,alternate,m,result_hides alternate (fun _ _ _ _ => rfl),
      works _ (Nat.le_refl _) (Nat.le_refl _)⟩

theorem last_slot (i j : Nat) (n : Nat) :
    Enough n (2*i+2) (2*j+2) ↔ n ≤ i+j+1 := by
  unfold Enough; omega

end Delegation.Mux
