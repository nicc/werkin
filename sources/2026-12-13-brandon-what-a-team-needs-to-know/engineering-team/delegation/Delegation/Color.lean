import Delegation.Counting

/-!
Report synthesis with no restriction on the codebook. A regression pair
is an undirected obligation to distinguish its endpoints. Multiplicity is
allowed. The report is constructed by greedy coloring, with a sharp
worst-case guarantee depending only on the number of obligations.
-/
namespace Delegation.Color

theorem size_of_prefix {xs : List Nat} {n : Nat} (occupied : ∀ i, i < n → i ∈ xs) :
    n ≤ xs.length := by
  induction n generalizing xs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have mem := occupied n (by omega)
    have sub : n ≤ (xs.erase n).length := ih (fun i hi =>
      (List.mem_erase_of_ne (Nat.ne_of_lt hi)).mpr (occupied i (by omega)))
    rw [List.length_erase_of_mem mem] at sub
    have pos : xs.length ≠ 0 := by
      intro eq
      simp [List.length_eq_zero_iff.mp eq] at mem
    omega

def scan (xs : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := scan xs n
    if i ∈ xs then n+1 else i

theorem scan_spec (xs : List Nat) (n : Nat) :
    (∀ i, i < scan xs n → i ∈ xs) ∧ (scan xs n ∈ xs → scan xs n = n) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    by_cases e : scan xs n ∈ xs
    · have eq := ih.2 e
      rw [scan,if_pos e]
      refine ⟨?_,fun _ => rfl⟩
      intro i hi
      by_cases ie : i = scan xs n
      · exact ie ▸ e
      · exact ih.1 i (by omega)
    · simp only [scan,if_neg e]
      exact ⟨ih.1,fun m => (e m).elim⟩

def fresh (xs : List Nat) := scan xs (xs.length + 1)

theorem fresh_le_length (xs : List Nat) : fresh xs ≤ xs.length :=
  size_of_prefix (scan_spec xs _).1

theorem fresh_avoids (xs : List Nat) : fresh xs ∉ xs := by
  intro mem
  have eq : fresh xs = xs.length + 1 := (scan_spec xs _).2 mem
  have le := fresh_le_length xs
  omega

theorem fresh_le {xs : List Nat} {k : Nat} (h : k ∉ xs) : fresh xs ≤ k := by
  apply Classical.byContradiction
  intro lt
  exact h ((scan_spec xs _).1 k (show k < fresh xs by omega))

variable {X : Type}
abbrev Edges (X : Type) := List (X × X)
def Distinct (es : Edges X) : Prop := ∀ p, p ∈ es → p.1 ≠ p.2
def Proper {Z : Type} (es : Edges X) (f : X → Z) : Prop :=
  ∀ p, p ∈ es → f p.1 ≠ f p.2

section Greedy
variable [DecidableEq X]

def hits (a : X) (p : X × X) := decide (a = p.1 ∨ a = p.2)
def rest (a : X) (es : Edges X) := es.filter fun p => !hits a p
def adjacent (a : X) (es : Edges X) :=
  (es.filter (hits a)).map (fun p => if a = p.1 then p.2 else p.1)

theorem accounting (a : X) (es : Edges X) :
    (rest a es).length + (adjacent a es).length = es.length := by
  simp only [adjacent, List.length_map, rest]
  exact Counting.split_length (hits a) es

theorem rest_smaller (a b : X) (es : Edges X) :
    (rest a ((a,b)::es)).length < ((a,b)::es).length := by
  have h := accounting a ((a,b)::es)
  have pos : (adjacent a ((a,b)::es)).length > 0 := by
    simp [adjacent,List.filter_cons,hits]
  omega

/-- Pick any endpoint, color all edges not touching it, give this vertex
the first label unused by its neighbors. Isolated vertices default to 0. -/
def greedy : Nat → Edges X → X → Nat
  | 0, _ => fun _ => 0
  | _+1, [] => fun _ => 0
  | n+1, (a,b)::es =>
    let sub := greedy n (rest a ((a,b)::es))
    let new := fresh ((adjacent a ((a,b)::es)).map sub)
    fun x => if x = a then new else sub x

theorem extend {a : X} {es : Edges X} {f : X → Nat}
    (ne : Distinct es) (proper : Proper (rest a es) f) :
    Proper es (fun x => if x = a then fresh ((adjacent a es).map f) else f x) := by
  rintro ⟨x,y⟩ mem
  have diff : x ≠ y := ne _ mem
  have avoid := fresh_avoids ((adjacent a es).map f)
  by_cases hx : x = a
  · subst x
    have hy := Ne.symm diff
    have neighbor : y ∈ adjacent a es :=
      List.mem_map.mpr ⟨(a,y),List.mem_filter.mpr ⟨mem,by simp [hits]⟩,by simp⟩
    simp only [if_pos rfl, if_neg hy]
    intro eq
    exact avoid (List.mem_map.mpr ⟨y,neighbor,eq.symm⟩)
  · by_cases hy : y = a
    · subst y
      have neighbor : x ∈ adjacent a es :=
        List.mem_map.mpr ⟨(x,a),List.mem_filter.mpr ⟨mem,by simp [hits]⟩,by simp [Ne.symm diff]⟩
      simp only [if_pos rfl, if_neg hx]
      intro eq
      exact avoid (List.mem_map.mpr ⟨x,neighbor,eq⟩)
    · simp only [if_neg hx,if_neg hy]
      exact proper (x,y) (List.mem_filter.mpr ⟨mem,by simp [hits,Ne.symm hx,Ne.symm hy]⟩)

theorem greedy_proper {fuel : Nat} {es : Edges X} (enough : es.length ≤ fuel)
    (diff : Distinct es) : Proper es (greedy fuel es) := by
  induction fuel generalizing es with
  | zero =>
    have e := List.length_eq_zero_iff.mp (show es.length = 0 by omega)
    simp [Proper,e]
  | succ n ih =>
    cases es with
    | nil => simp [Proper]
    | cons p es =>
      obtain ⟨a,b⟩ := p
      rw [greedy]
      exact extend diff (ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (rest_smaller a b es) enough))
        (fun _ hm => diff _ (List.mem_filter.mp hm).1))

/-- Fundamental edge bound for greedy coloring. Removing the chosen
vertex either forbids fewer than q labels or removes at least q edges,
in which case q-1 labels suffice for everything else. -/
theorem greedy_bound {fuel q : Nat} {es : Edges X}
    (positive : 0 < q) (small : 2*es.length < q*(q+1)) (x : X) :
    greedy fuel es x < q := by
  induction fuel generalizing q es x with
  | zero => exact positive
  | succ n ih =>
    cases es with
    | nil => exact positive
    | cons p es =>
      obtain ⟨a,b⟩ := p
      let edges := (a,b)::es
      let sub := greedy n (rest a edges)
      let forbidden := (adjacent a edges).map sub
      have account := accounting a edges
      have size : 2*edges.length < q*(q+1) := small
      change (if x = a then fresh forbidden else sub x) < q
      split
      · by_cases few : (adjacent a edges).length < q
        · exact Nat.lt_of_le_of_lt (fresh_le_length _) (by simpa [forbidden] using few)
        · cases q with
          | zero => omega
          | succ k =>
            have pos : 0 < k := by
              by_cases h : k = 0
              · subst k; omega
              · omega
            have large : 2 * (rest a edges).length < k*(k+1) := by
              have eq : (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) := by
                rw [Nat.mul_succ, Nat.succ_mul k (k+1)]
                omega
              omega
            have avail : k ∉ forbidden := by
              intro mem
              obtain ⟨y,_,eq⟩ := List.mem_map.mp mem
              exact (Nat.ne_of_lt (ih pos large y)) eq
            exact Nat.lt_succ_of_le (fresh_le avail)
      · exact ih positive (by omega) x

def labels (es : Edges X) := greedy es.length es

theorem synthesize {es : Edges X} {q : Nat}
    (small : 2*es.length < q*(q+1)) (ne : Distinct es) :
    Proper es (labels es) ∧ ∀ x, labels es x < q := by
  have pos : 0 < q := by cases q <;> omega
  exact ⟨greedy_proper (Nat.le_refl _) ne,greedy_bound pos small⟩

end Greedy
end Delegation.Color
