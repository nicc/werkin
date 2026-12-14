import Delegation.Core

/-!
One directory lookup reveals which of arbitrarily many records matters.
Measure uniform-cost probes of this fixed catalog, not bits or tokens.
No precomputed answer is offered. An adaptive reader first sees the
directory and then queries one record. A fixed set must include every record.
-/
namespace Delegation.Adaptive

variable {K : Type}
abbrev World (K : Type) := K × (K → Bool)
def answer (w : World K) := w.2 w.1

-- none is the directory, some k is the record with key k.
def lookup (k : Option K) (w : World K) : K ⊕ Bool :=
  match k with
  | none => .inl w.1
  | some j => .inr (w.2 j)

def reader (K : Type) : Team (World K) Unit (World K) Unit :=
  ⟨fun _ => (), id, fun _ => (), fun _ => 0⟩

/-- Only oracle replies can influence the second query and final answer. -/
structure TwoReads (K : Type) where
  first : Option K
  second : K ⊕ Bool → Option K
  finish : K ⊕ Bool → K ⊕ Bool → Bool

def run (p : TwoReads K) (w : World K) : Bool :=
  let first := lookup p.first w
  p.finish first (lookup (p.second first) w)

def plan (K : Type) : TwoReads K :=
  ⟨none, (fun | .inl k => some k | .inr _ => none),
    (fun _ r => match r with | .inr b => b | .inl _ => false)⟩

theorem adaptive_two (w : World K) : run (plan K) w = answer w := by rfl

theorem fixed_needs_every_record (keep : Option K → Prop)
    (works : Exact (reader K) 0 (bundle lookup keep) answer) (k : K) :
    keep (some k) := by
  classical
  let x : World K := (k, fun _ => false)
  let y : World K := (k, fun j => decide (j = k))
  have h : Conflict (reader K) 0 answer x y :=
    ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl, by simp [answer, x, y]⟩
  obtain ⟨index, present, diff⟩ :=
    (exact_iff_cover (reader K) 0 answer lookup keep).mp works x y h
  cases index with
  | none => exact (diff rfl).elim
  | some j =>
    by_cases eq : j = k
    · exact eq ▸ present
    · exact (diff (by simp [reader, lookup, x, y, eq])).elim

theorem fixed_needs_directory (keep : Option K → Prop)
    (works : Exact (reader K) 0 (bundle lookup keep) answer)
    (i j : K) (ne : i ≠ j) : keep none := by
  classical
  let data := fun k : K => decide (i = k)
  let x : World K := (i, data)
  let y : World K := (j, data)
  have h : Conflict (reader K) 0 answer x y :=
    ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl, by simp [answer, x, y, data, ne]⟩
  obtain ⟨index, present, diff⟩ :=
    (exact_iff_cover (reader K) 0 answer lookup keep).mp works x y h
  cases index with
  | none => exact present
  | some _ => exact (diff rfl).elim

end Delegation.Adaptive
