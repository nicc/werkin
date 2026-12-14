import Delegation.SharedCauses

/-!
One suspect source, unknown verdict. Each check bypasses two sources,
and must give the true verdict if either is the suspect. Other replies
are unrestricted. Every remaining source is compatible with both
verdicts, just one of them, or neither.
-/
namespace Delegation.Elimination

abbrev Test := Nat × Nat
structure Pool where
  both : List Nat
  no : List Nat
  yes : List Nat

def start (n : Nat) : Pool := ⟨List.range n,[],[]⟩
def Clean (p : Pool) := (p.both ++ p.no ++ p.yes).Nodup
def Live (p : Pool) (r : Nat) (t : Bool) := r ∈ p.both ∨ r ∈ (if t then p.yes else p.no)
def hits (q : Test) (r : Nat) := r == q.1 || r == q.2
def touched (q : Test) (xs : List Nat) := xs.filter (hits q)
def missed (q : Test) (xs : List Nat) := xs.filter fun r => !hits q r

def step (p : Pool) (q : Test) (answer : Bool) : Pool :=
  let u := missed q p.both
  let a := touched q p.both
  if answer then ⟨u,missed q p.no,a ++ p.yes⟩ else ⟨u,a ++ p.no,missed q p.yes⟩

variable {p : Pool} {xs ys : List Nat} {r : Nat} {q : Test} {t a : Bool}

theorem from_start (n r : Nat) (t : Bool) : Live (start n) r t ↔ r < n := by
  simp [start,Live]

theorem update : Live (step p q a) r t ↔ Live p r t ∧ (hits q r = true → a = t) := by
  cases a <;> cases t <;> cases h : hits q r <;> simp [Live,step,touched,missed,h]

theorem take_both (q : Test) (xs : List Nat) :
    (missed q xs ++ touched q xs).Perm xs := by
  simpa [missed,touched] using List.filter_append_perm (fun r => !hits q r) xs

theorem clean_step (clean : Clean p) (q : Test) (a : Bool) : Clean (step p q a) := by
  have pre := (((take_both q p.both).append_right p.no).append_right p.yes).symm.nodup clean
  cases a
  · simp only [Clean,step,Bool.false_eq_true,if_false]
    rw [← List.append_assoc]
    exact ((List.Sublist.refl _).append (List.filter_sublist (p := fun i => !hits q i))).nodup pre
  · simp only [Clean,step,if_true]
    have sw := (((List.perm_append_comm : (touched q p.both ++ p.no).Perm (p.no ++ touched q p.both)).append_left
      (missed q p.both)).append_right p.yes)
    simp only [List.append_assoc] at sw pre ⊢
    exact ((List.Sublist.refl _).append
      ((List.filter_sublist (p := fun i => !hits q i)).append (List.Sublist.refl _))).nodup
        (sw.nodup pre)

theorem simple (n : Nat) : Clean (start n) := by simp [Clean,start,List.nodup_range]

theorem sum (q : Test) (xs : List Nat) :
    (missed q xs).length + (touched q xs).length = xs.length := by
  simpa using (take_both q xs).length_eq

theorem at_most (clean : Clean p) (q : Test) :
    (touched q p.both).length + (touched q p.no).length + (touched q p.yes).length ≤ 2 := by
  have a : touched q (p.both ++ p.no ++ p.yes) ⊆ [q.1,q.2] := by
    intro i h
    simpa [hits] using (List.mem_filter.mp h).2
  have l := Provenance.packed (List.filter_sublist.nodup clean) a
  simpa [touched,List.filter_append,Nat.add_assoc] using l

end Delegation.Elimination
