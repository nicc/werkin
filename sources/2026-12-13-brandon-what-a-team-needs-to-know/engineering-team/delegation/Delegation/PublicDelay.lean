import Delegation.PublicGaps

/-!
The longest constant interval of the count response forces that many
rounds if the team uses the fewest possible public records.
-/
namespace Delegation.Symmetric
open First Thresholds Gap

variable {M A : Type} {p : Protocol Nat M} {n d : Nat}

theorem latency (loc : Local (individuals n) p d)
    {f : Nat → A} {K : Keys} {xs : List Nat} {a : Run} {t g : Nat}
    (clean : xs.Nodup) (e : Changes f K) (v : SolvesSlice p n d xs a f)
    (long : Largest xs.length K g) (real : g < xs.length)
    (tight : Budget p n d (Slice xs a) (capacity xs.length K))
    (same : Agrees p n t (Slice xs a)) : t+g+1 ≤ d := by
  have on := Gap.live long.2 real
  have diff := difference e on clean v
  have lt : t < d := Nat.lt_of_not_ge fun le =>
    diff (fun _ _ a b => restrict (same _ _ a b) le)
  obtain ⟨i,_,⟨x,y,hx,hy,neq⟩,fixed⟩ := reveals loc diff
  have mi : i ∈ xs := Classical.byContradiction fun l =>
    neq ((hx i l).trans (hy i l).symm)
  let ys := xs.erase i
  have index : xs.Perm (i::ys) := List.perm_cons_erase mi
  have rest := (List.nodup_cons.mp (index.nodup clean)).2
  have len : xs.length = ys.length+1 := index.length_eq
  have small : ys.length < xs.length := by omega
  have both := exact_children loc clean index e v on tight fixed
  have budget (b : Bool) :
      Budget p n d (Slice ys (setFlag a i b)) (capacity ys.length (subtask K b)) := by
    cases b
    · exact both.1
    · exact both.2
  have sub (b : Bool) : Changes (if b then lift f else f) (subtask K b) := by
    cases b
    · exact e
    · exact raised e
  rw [len] at long
  by_cases early : g < ys.length
  · obtain ⟨b,inside⟩ := pass_gap long early
    exact latency loc rest (sub b) (cut clean index v b) inside early
      (budget b) (inherit clean index same b)
  · have eq : g = ys.length := by omega
    subst g
    by_cases pos : 0 < ys.length
    · obtain ⟨b,off,inside⟩ := extreme long pos
      have empty := budget (!b)
      rw [dormant off] at empty
      have next := pause loc lt clean index same (one_class empty) b
      have later := latency loc rest (sub b) (cut clean index v b) inside (by omega)
        (budget b) next
      omega
    · omega
termination_by xs.length
decreasing_by
  · exact small
  · exact small

theorem deadline {f : Nat → A} {K : Keys} {g : Nat}
    (long : Largest n K g) (real : g < n)
    (e : Changes f K) (loc : Local (individuals n) p d) (v : Computes p n d f)
    (lim : Limit (individuals n) p d (capacity n K)) : g+1 ≤ d := by
  have solved : SolvesSlice p n d (List.range n) ok f := fun x y _ _ => v x y
  have h := latency (xs := List.range n) (g := g) (t := 0) loc List.nodup_range e solved
    (by rwa [List.length_range]) (by rwa [List.length_range])
    (by rw [List.length_range]; exact fun rs diff _ => lim rs diff)
    (fun _ _ _ _ _ l => (Nat.not_lt_zero _ l).elim)
  simpa using h

end Delegation.Symmetric
