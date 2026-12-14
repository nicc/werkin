import Delegation.Allocation

/-!
The sharp bound exists even for infinitely many events, encoders and
report values. Individual hidden charges must be bounded by the
per-cycle credit. This proof uses classical selection for the abstract
case. The finite instances have explicit constructions.
-/
namespace Delegation.Settlement
open Pareto Linear Balances

variable {k : Nat} {W S Z X : Type}

theorem maximum (f : X → Nat) (x : X) {n : Nat} (cap : ∀ i, f i ≤ n) :
    ∃ i, ∀ j, f j ≤ f i := by
  induction n with
  | zero => exact ⟨x,fun j => Nat.le_trans (cap j) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases yes : ∃ i, f i = n+1
    · obtain ⟨i,eq⟩ := yes
      exact ⟨i,fun j => eq.symm ▸ cap j⟩
    · exact ih (fun i => by
        have ne : f i ≠ n+1 := fun eq => yes ⟨i,eq⟩
        have := cap i
        omega)

theorem minimum (f : X → Nat) (x : X) : ∃ i, ∀ j, f i ≤ f j := by
  obtain ⟨i,ok⟩ := maximum (fun j => f x + 1 - f j) x
    (n := f x + 1) (fun _ => Nat.sub_le _ _)
  have large := ok x
  exact ⟨i,fun j => by have := ok j; omega⟩

variable (j : Job k W S Z)
def Bounded := ∀ s w, Le (j.charge s w) j.credit

def Encloses (s : S) (p : Z → Cost k) :=
  (∀ w, Le (j.charge s w) (p (j.report s w))) ∧
  (∀ z, Le (p z) j.credit) ∧
  (∀ w i, ∃ u, j.report s u = j.report s w ∧ p (j.report s w) i ≤ j.charge s u i) ∧
  ∀ z, (∀ w, j.report s w ≠ z) → mass (p z) = 0

theorem corners (valid : Bounded j) (s : S) (x : W) : ∃ p, Encloses j s p := by
  classical
  let part := fun z i w => if j.report s w = z then j.charge s w i else 0
  have capped (z : Z) (i : Fin k) (w : W) : part z i w ≤ j.credit i := by
    unfold part
    split
    · exact valid _ _ _
    · exact Nat.zero_le _
  let pick := fun z i => Classical.choose (maximum (part z i) x (capped z i))
  let p := fun z i => part z i (pick z i)
  have best (z : Z) (i : Fin k) (w : W) : part z i w ≤ p z i :=
    Classical.choose_spec (maximum (part z i) x (capped z i)) w
  refine ⟨p,?_,fun z i => capped _ _ _,?_,?_⟩
  · intro w i
    simpa [part] using best (j.report s w) i w
  · intro w i
    let z := j.report s w
    by_cases hit : j.report s (pick z i) = z
    · exact ⟨pick z i,hit,by change part z i (pick z i) ≤ _; simp [part,hit]⟩
    · exact ⟨w,rfl,by change part z i (pick z i) ≤ _; simp [part,hit]⟩
  · intro z miss
    have eq : p z = zero k := funext (fun i => if_neg (miss _))
    rw [eq,empty]

def Attains (s : S) (r : Nat) :=
  (∃ p, Upper j s p r) ∧ ∃ w v, r = mass v ∧ ∀ i,
    ∃ u, j.report s u = j.report s w ∧ v i ≤ j.charge s u i

theorem optimum (valid : Bounded j) (s : S) (x : W) : ∃ r, Attains j s r := by
  obtain ⟨p,h⟩ := corners j valid s x
  obtain ⟨w,big⟩ := maximum (fun w => mass (p (j.report s w))) x
    (fun _ => more (h.2.1 _))
  refine ⟨_,⟨p,?_,h.1⟩,w,p (j.report s w),rfl,h.2.2.1 w⟩
  intro z
  refine ⟨h.2.1 z,?_⟩
  by_cases hit : ∃ w, j.report s w = z
  · obtain ⟨u,rfl⟩ := hit
    exact big u
  · rw [h.2.2.2 z (fun u e => hit ⟨u,e⟩)]
    exact Nat.zero_le _

theorem exists_sharp (valid : Bounded j) (s : S) (w : W) : ∃ r, Sharp j r := by
  let price := fun h => Classical.choose (optimum j valid h w)
  have claim (h : S) : Attains j h (price h) := Classical.choose_spec (optimum j valid h w)
  obtain ⟨i,least⟩ := minimum price s
  refine ⟨price i,?_,i,(claim i).1⟩
  intro h
  obtain ⟨u,v,eq,ok⟩ := (claim h).2
  exact ⟨u,v,Nat.le_trans (least h) (Nat.le_of_eq eq),ok⟩

theorem order {r t : Nat} (l : Lower j r) {s : S} {p : Z → Cost k} (u : Upper j s p t) :
    r ≤ t := by
  obtain ⟨w,v,le,h⟩ := l s
  refine Nat.le_trans le (Nat.le_trans (more ?_) (u.1 (j.report s w)).2)
  intro i
  obtain ⟨a,eq,ok⟩ := h i
  rw [← eq]
  exact Nat.le_trans ok (u.2 _ _)

theorem unique {r t : Nat} (l : Sharp j r) (u : Sharp j t) : r = t := by
  obtain ⟨_,_,i⟩ := l.2
  obtain ⟨_,_,h⟩ := u.2
  exact Nat.le_antisymm (order _ l.1 h) (order _ u.1 i)

theorem one_cycle (valid : Bounded j) (s : S) (w : W) (x : Cost k) :
    Lasts j x ↔ Possible j 1 (zero k) := by
  obtain ⟨r,sharp⟩ := exists_sharp j valid s w
  rw [threshold _ sharp,exact _ sharp,empty,Nat.one_mul]
  omega

end Delegation.Settlement
