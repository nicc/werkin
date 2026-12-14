import Delegation.PublicMargin

/-! Shortcut the subset search whenever a matching packing is visible.
The packing test also works for some non-interval teams. -/
namespace Delegation.First

variable {I : Type} (s : Staff I) (n : Nat)

def aloneAtStarts :=
  s.people.all fun i =>
    let seen := (starts s n).filter (s.view i)
    seen.all fun j => seen.all fun k => decide (j = k)

def makeCover :=
  if coversTest s n s.people then
    if aloneAtStarts s n then some (chosen s n)
    else (smallest s n).map Prod.snd
  else none

variable {s n}

theorem quick_certificate (h : aloneAtStarts s n = true) : Packing s n (starts s n) := by
  refine ⟨distinct_starts _ _,?_,?_⟩
  · intro j m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact before_end _ _ (List.mem_range.mp mt)
  · intro i mi j mj k mk a b
    have v := List.all_eq_true.mp h i mi
    have r := List.all_eq_true.mp v j (List.mem_filter.mpr ⟨mj,a⟩)
    exact of_decide_eq_true (List.all_eq_true.mp r k (List.mem_filter.mpr ⟨mk,b⟩))

theorem pack_vs_cover {xs : List Nat} {is : List I} (pack : Packing s n xs)
    (h : Covers s n is) : xs.length ≤ is.length := by
  apply Conflict.distinct_witness (fun j i => s.view i j = true) pack.unique
  intro j m
  obtain ⟨i,mi,a⟩ := h.2 _ (pack.bound j m)
  exact ⟨i,mi,a,fun k mk ne v => ne (pack.separate i (h.1 mi) k mk j m v a)⟩

theorem quick_min (h : aloneAtStarts s n = true) (see : Seen s n) :
    Least s n (chosen s n) := by
  refine ⟨coverage _ _ see,?_⟩
  intro js cv
  have le := pack_vs_cover (quick_certificate h) cv
  simpa [starts,headcount] using le

theorem covers_ok : coversTest s n s.people = true ↔ Seen s n := by
  simp [coversTest,Seen]

theorem finish (clean : s.people.Nodup) (n : Nat) :
    match makeCover s n with
    | none => ¬ Seen s n
    | some is => Least s n is := by
  cases yes : coversTest s n s.people with
  | false =>
    simp only [makeCover,yes,Bool.false_eq_true,if_false]
    exact fun see => Bool.false_ne_true (yes.symm.trans (covers_ok.mpr see))
  | true =>
    have see := covers_ok.mp yes
    cases quick : aloneAtStarts s n with
    | true =>
      simp only [makeCover,yes,quick,if_true]
      exact quick_min quick see
    | false =>
      cases e : smallest s n with
      | none => exact ((absent clean).mp e see).elim
      | some z =>
        simp only [makeCover,yes,quick,Bool.false_eq_true,if_true,if_false,e,Option.map_some]
        exact (found_min clean (k := z.1) (is := z.2) e).1

theorem target {n d c : Nat} {is : List I} (clean : s.people.Nodup)
    (hit : makeCover s n = some is) (pos : 0 < d) :
    Can s n d c ↔ minimum d is.length ≤ c := by
  have h := finish clean n
  rw [hit] at h
  exact cover_law h.1 h.2 _ _ pos

end Delegation.First
