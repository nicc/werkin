import Delegation.Score

/-!
Composition of exact solvers. Serial composition assumes independent
subproblems once a common architecture is selected. A setup price is
paid once. Choices and feasible plans need no equality instance.
-/
namespace Delegation.Optimization

abbrev Problem (X : Type) := Nat → X → Prop
abbrev Solution (X : Type) := Option (Nat × X)

structure Exact {X : Type} (P : Problem X) (s : Solution X) : Prop where
  sound : ∀ v x, s = some (v,x) → P v x
  complete : ∀ u y, P u y → ∃ v x, s = some (v,x) ∧ v ≤ u

variable {X Y J D : Type}

theorem least {P : Problem X} {s : Solution X} (h : Exact P s) {v : Nat} {x : X}
    (hit : s = some (v,x)) : P v x ∧ ∀ u y, P u y → v ≤ u := by
  refine ⟨h.sound _ _ hit,?_⟩
  intro u y ok
  obtain ⟨w,z,ans,le⟩ := h.complete _ _ ok
  rw [hit] at ans
  exact (Prod.mk.inj (Option.some.inj ans)).1.symm ▸ le

theorem failure {P : Problem X} {s : Solution X} (h : Exact P s) :
    s = none ↔ ¬ ∃ u y, P u y := by
  constructor
  · rintro lose ⟨u,y,ok⟩
    obtain ⟨v,x,hit,_⟩ := h.complete u y ok
    rw [lose] at hit
    contradiction
  · intro impossible
    cases out : s with
    | none => rfl
    | some pair => exact (impossible ⟨_,_,h.sound _ _ out⟩).elim

/-- The output retains the chosen design as well as its local plan. -/
def alternatives (ds : List D) (price : D → Nat) (opt : D → Solution X) :
    List (Nat × (D × X)) :=
  ds.filterMap fun d => (opt d).map (fun result => (price d + result.1,(d,result.2)))

def select (ds : List D) (price : D → Nat) (opt : D → Solution X) :
    Solution (D × X) :=
  Score.best (alternatives ds price opt)

def Choice (ds : List D) (price : D → Nat) (P : D → Problem X) : Problem (D × X) :=
  fun v pair => pair.1 ∈ ds ∧ ∃ u, P pair.1 u pair.2 ∧ v = price pair.1 + u

theorem select_exact {P : D → Problem X} {opt : D → Solution X}
    (ds : List D) (price : D → Nat) (sub : ∀ d, Exact (P d) (opt d)) :
    Exact (Choice ds price P) (select ds price opt) := by
  constructor
  · rintro v ⟨d,x⟩ output
    obtain ⟨e,mem,hit⟩ := List.mem_filterMap.mp (Score.best_spec output).1
    cases h : opt e with
    | none => simp [h] at hit
    | some ans =>
      obtain ⟨u,y⟩ := ans
      simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨rfl,rfl,rfl⟩ := hit
      exact ⟨mem,u,(sub _).sound _ _ h,rfl⟩
  · rintro v ⟨d,x⟩ ⟨mem,u,ok,rfl⟩
    obtain ⟨z,y,hit,le⟩ := (sub d).complete _ _ ok
    have row : (price d+z,(d,y)) ∈ alternatives ds price opt :=
      List.mem_filterMap.mpr ⟨d,mem,by simp [hit]⟩
    obtain ⟨answer,found,low⟩ := Score.best_le row
    exact ⟨answer.1,answer.2,found,Nat.le_trans low (Nat.add_le_add_left le _)⟩

def sequence (opt : J → Solution X) : List J → Option (Nat × List X)
  | [] => some (0,[])
  | j::js => do
    let here ← opt j
    let next ← sequence opt js
    return (here.1 + next.1, here.2 :: next.2)

def Joint (P : J → Problem X) : List J → Problem (List X)
  | [], v, xs => v = 0 ∧ xs = []
  | _::_, _, [] => False
  | j::js, v, x::xs => ∃ u w, P j u x ∧ Joint P js w xs ∧ v = u+w

theorem sequence_exact {P : J → Problem X} {opt : J → Solution X}
    (js : List J) (sub : ∀ j, Exact (P j) (opt j)) :
    Exact (Joint P js) (sequence opt js) := by
  induction js with
  | nil =>
    constructor
    · intro v xs hit
      simp [sequence] at hit
      exact ⟨hit.1.symm,hit.2⟩
    · intro v xs ok
      exact ⟨0,[],rfl,Nat.zero_le _⟩
  | cons j js ih =>
    constructor
    · intro v xs hit
      simp only [sequence,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨⟨u,x⟩,hu,⟨w,ys⟩,hw,eq⟩ := hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨u,w,(sub _).sound _ _ hu,ih.sound _ _ hw,rfl⟩
    · intro v xs ok
      cases xs with
      | nil => exact False.elim ok
      | cons x xs =>
        obtain ⟨u,w,hx,tail,rfl⟩ := ok
        obtain ⟨a,y,here,la⟩ := (sub j).complete _ _ hx
        obtain ⟨b,ys,there,lb⟩ := ih.complete _ _ tail
        exact ⟨a+b,y::ys,by simp [sequence,here,there],Nat.add_le_add la lb⟩

theorem joint_length {P : J → Problem X} {js : List J} {v : Nat} {xs : List X}
    (ok : Joint P js v xs) : xs.length = js.length := by
  induction js generalizing v xs with
  | nil => exact List.length_eq_zero_iff.mpr ok.2
  | cons j js ih =>
    cases xs with
    | nil => exact False.elim ok
    | cons x xs =>
      obtain ⟨_,_,_,tail,_⟩ := ok
      exact congrArg Nat.succ (ih tail)

theorem component {P : J → Problem X} {js : List J} {v : Nat} {xs : List X}
    (ok : Joint P js v xs) {j : J} {x : X} (pair : (j,x) ∈ js.zip xs) :
    ∃ u, u ≤ v ∧ P j u x := by
  induction js generalizing v xs with
  | nil => simp at pair
  | cons z js ih =>
    cases xs with
    | nil => exact False.elim ok
    | cons y xs =>
      obtain ⟨u,w,h,tail,rfl⟩ := ok
      rcases List.mem_cons.mp pair with eq|mem
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨u,Nat.le_add_right _ _,h⟩
      · obtain ⟨a,le,ha⟩ := ih tail mem
        exact ⟨a,by omega,ha⟩

end Delegation.Optimization
