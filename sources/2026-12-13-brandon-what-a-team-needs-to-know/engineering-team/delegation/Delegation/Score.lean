import Delegation.Planner

/-! Optimize secondary objectives jointly with a hard protocol grammar.
A cost algebra can charge the larger branch, both branches, or an arbitrary
isotone combination. The score does not affect which actions are legal. -/
namespace Delegation.Score
open Planner

variable {X S Q A : Type}

def best : List (Nat × X) → Option (Nat × X)
  | [] => none
  | z :: zs =>
    match best zs with
    | none => some z
    | some y => if z.1 ≤ y.1 then some z else some y

theorem best_none {xs : List (Nat × X)} : best xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [best]
  | cons z zs =>
    cases h : best zs with
    | none => simp [best,h]
    | some y => by_cases le : z.1 ≤ y.1 <;> simp [best,h,le]

theorem best_spec {xs : List (Nat × X)} {z : Nat × X} (h : best xs = some z) :
    z ∈ xs ∧ ∀ y, y ∈ xs → z.1 ≤ y.1 := by
  induction xs generalizing z with
  | nil => simp [best] at h
  | cons a as ih =>
    cases e : best as with
    | none =>
      have nil := best_none.mp e
      simp only [best,e,Option.some.injEq] at h
      subst z
      simp [nil]
    | some b =>
      have sub := ih e
      by_cases le : a.1 ≤ b.1
      · simp only [best,e,if_pos le,Option.some.injEq] at h
        subst z
        refine ⟨List.mem_cons_self, ?_⟩
        intro y mem
        rcases List.mem_cons.mp mem with eq|my
        · exact eq ▸ Nat.le_refl _
        · exact Nat.le_trans le (sub.2 y my)
      · simp only [best,e,if_neg le,Option.some.injEq] at h
        subst z
        refine ⟨List.mem_cons_of_mem _ sub.1, ?_⟩
        intro y mem
        rcases List.mem_cons.mp mem with eq|my
        · rw [eq]; omega
        · exact sub.2 y my

theorem best_le {xs : List (Nat × X)} {z : Nat × X} (h : z ∈ xs) :
    ∃ y, best xs = some y ∧ y.1 ≤ z.1 := by
  cases e : best xs with
  | none => simp [best_none.mp e] at h
  | some y => exact ⟨y,rfl,(best_spec e).2 z h⟩

structure Rule (S Q A : Type) where
  leaf : S → A → Nat
  fork : S → Q → Nat → Nat → Nat
  monotone : ∀ s q i j i' j', i ≤ i' → j ≤ j' → fork s q i j ≤ fork s q i' j'

def charge (g : Game S Q A) (r : Rule S Q A) (s : S) : Plan Q A → Nat
  | .stop a => r.leaf s a
  | .ask q l u =>
    r.fork s q (charge g r (g.next s q false) l) (charge g r (g.next s q true) u)

abbrev Entry (Q A : Type) := Nat × Plan Q A

def leaves (g : Game S Q A) (r : Rule S Q A) (s : S) : List (Entry Q A) :=
  (g.terminal s).map fun a => (r.leaf s a, .stop a)

def weigh (r : Rule S Q A) (s : S) (q : Q) (child : Bool → Option (Entry Q A)) :
    Option (Entry Q A) := do
  let l ← child false
  let u ← child true
  return (r.fork s q l.1 u.1, .ask q l.2 u.2)

/-- Bellman recursion. Share the choice of first probe across possible worlds,
then optimize its continuations separately. -/
def solve (g : Game S Q A) (r : Rule S Q A) : Nat → S → Option (Entry Q A)
  | 0, s => best (leaves g r s)
  | n+1, s => best (leaves g r s ++
    (g.moves s).filterMap (fun q => weigh r s q (fun b => solve g r n (g.next s q b))))

variable (g : Game S Q A) (r : Rule S Q A)

theorem valid_result {n : Nat} {s : S} {z : Entry Q A} (h : solve g r n s = some z) :
    Fits g s n z.2 ∧ charge g r s z.2 = z.1 := by
  induction n generalizing s z with
  | zero =>
    rw [solve] at h
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp (best_spec h).1
    exact ⟨⟨mem, Nat.le_refl _⟩,rfl⟩
  | succ n ih =>
    rw [solve] at h
    rcases List.mem_append.mp (best_spec h).1 with leaf | fork
    · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp leaf
      exact ⟨⟨mem, Nat.zero_le _⟩,rfl⟩
    · obtain ⟨q,mem,choice⟩ := List.mem_filterMap.mp fork
      simp only [weigh,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at choice
      obtain ⟨l,hl,u,hu,rfl⟩ := choice
      obtain ⟨lv,lc⟩ := ih hl
      obtain ⟨uv,uc⟩ := ih hu
      refine ⟨(ask_fits g s n q l.2 u.2).mpr ⟨mem,lv,uv⟩,?_⟩
      simp only [charge,lc,uc]

theorem dominates {n : Nat} {s : S} {p : Plan Q A} (hp : Fits g s n p) :
    ∃ z, solve g r n s = some z ∧ z.1 ≤ charge g r s p := by
  induction n generalizing s p with
  | zero =>
    cases p with
    | stop a =>
      rw [solve]
      exact best_le (z := (r.leaf s a, Plan.stop a)) (List.mem_map.mpr ⟨a,hp.1,rfl⟩)
    | ask q l u => simp [Fits,height] at hp
  | succ n ih =>
    rw [solve]
    cases p with
    | stop a =>
      exact best_le (z := (r.leaf s a, Plan.stop a))
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,hp.1,rfl⟩)))
    | ask q l u =>
      obtain ⟨mem,vl,vu⟩ := (ask_fits g s n q l u).mp hp
      obtain ⟨x,hx,lx⟩ := ih vl
      obtain ⟨y,hy,ly⟩ := ih vu
      let z : Entry Q A := (r.fork s q x.1 y.1, .ask q x.2 y.2)
      have hz : z ∈ leaves g r s ++
          (g.moves s).filterMap (fun i => weigh r s i (fun b => solve g r n (g.next s i b))) := by
        apply List.mem_append.mpr
        right
        exact List.mem_filterMap.mpr ⟨q,mem,by simp [weigh,hx,hy,z]⟩
      obtain ⟨a,f,m⟩ := best_le hz
      exact ⟨a,f,Nat.le_trans m (r.monotone s q _ _ _ _ lx ly)⟩

theorem optimal {n : Nat} {s : S} {z : Entry Q A} (h : solve g r n s = some z) :
    Fits g s n z.2 ∧ charge g r s z.2 = z.1 ∧ ∀ p, Fits g s n p → z.1 ≤ charge g r s p := by
  obtain ⟨valid,eq⟩ := valid_result g r h
  refine ⟨valid,eq,?_⟩
  intro p hp
  obtain ⟨y,e,le⟩ := dominates g r hp
  rw [h] at e
  exact Option.some.inj e ▸ le

theorem failure_iff (n : Nat) (s : S) : solve g r n s = none ↔ ¬ Solvable g s n := by
  constructor
  · rintro none ⟨p,h⟩
    obtain ⟨a,found,_⟩ := dominates g r h
    rw [none] at found
    contradiction
  · intro lose
    cases got : solve g r n s with
    | none => rfl
    | some z => exact (lose ⟨z.2,(valid_result g r got).1⟩).elim

end Delegation.Score
