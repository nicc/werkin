import Delegation.Color
import Delegation.Core

namespace Delegation.Color
variable {X : Type}

def clique : List X → Edges X
  | [] => []
  | a::xs => xs.map (a,·) ++ clique xs

theorem clique_size (xs : List X) :
    2*(clique xs).length = xs.length*(xs.length-1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [clique,List.length_append,List.length_map,List.length_cons,
      Nat.mul_add,ih,Nat.succ_sub_one,Nat.succ_mul xs.length xs.length]
    cases xs.length with
    | zero => rfl
    | succ n =>
      rw [Nat.succ_sub_one,Nat.mul_succ (n+1) n]
      omega

theorem clique_iff {Y : Type} (xs : List X) (f : X → Y) :
    Proper (clique xs) f ↔ xs.Pairwise (fun x y => f x ≠ f y) := by
  induction xs with
  | nil => simp [clique,Proper]
  | cons a xs ih =>
    rw [List.pairwise_cons,← ih]
    constructor
    · intro p
      exact ⟨fun b hb => p (a,b) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨b,hb,rfl⟩))),
        fun x hx => p x (List.mem_append.mpr (.inr hx))⟩
    · rintro ⟨ha,ht⟩ p hp
      rcases List.mem_append.mp hp with m|m
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
        exact ha b hb
      · exact ht _ m

/-- For unrestricted codebooks, the threshold is triangular, rather
than the smaller threshold of linear parity reports. -/
def Universal (q m : Nat) :=
  ∀ (X : Type) (es : Edges X), es.length ≤ m → Distinct es → ∃ f : X → Fin q, Proper es f

theorem universal_iff (q m : Nat) : Universal q m ↔ 2*m < q*(q+1) := by
  classical
  constructor
  · intro all
    apply Classical.byContradiction
    intro big
    let vertices := List.finRange (q+1)
    have len : vertices.length = q+1 := List.length_finRange
    have size : (clique vertices).length ≤ m := by
      have h := clique_size vertices
      rw [len,Nat.succ_sub_one,Nat.mul_comm (q+1) q] at h
      omega
    have diff : Distinct (clique vertices) := (clique_iff vertices id).mpr (Counting.distinct_fin _)
    obtain ⟨f,h⟩ := all _ _ size diff
    have inj := (clique_iff _ _).mp h
    have dis : (vertices.map f).Nodup := List.pairwise_map.mpr inj
    have bound := Counting.pair_ne_bound dis
    rw [List.length_map,len] at bound
    omega
  · intro small T es le distinct
    obtain ⟨good,bound⟩ := synthesize (q := q) (es := es) (by omega) distinct
    exact ⟨fun x => ⟨labels es x,bound x⟩,fun p mem eq => good p mem (congrArg Fin.val eq)⟩

theorem eleven_bit_free : Universal 2048 2098175 ∧ ¬ Universal 2048 2098176 := by
  rw [universal_iff,universal_iff]
  decide

/-- A catalog need not have one edge per pair of events. It only needs
to cover all conflicting pairs of *briefing inputs*. -/
theorem compile_briefing {E I H L A : Type} [DecidableEq H] [Nonempty A]
    (t : Team E I H L) (d : Nat) (q : E → A) (es : Edges H) (colors : Nat)
    (rep : ∀ x y, Conflict t d q x y →
      (t.start x,t.start y) ∈ es ∨ (t.start y,t.start x) ∈ es)
    (diff : Distinct es) (small : 2*es.length < colors*(colors+1)) :
    Exact t d (labels es) q ∧ ∀ x, labels es x < colors := by
  obtain ⟨ok,limit⟩ := synthesize small diff
  refine ⟨(exact_iff_separates _ _ _ _).mpr ?_,limit⟩
  intro x y h
  rcases rep x y h with m|m
  · exact ok _ m
  · exact Ne.symm (ok _ m)

end Delegation.Color
