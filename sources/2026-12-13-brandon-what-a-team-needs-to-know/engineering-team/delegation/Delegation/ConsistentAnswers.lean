import Delegation.Checklist

/-!
The lower bound still holds if every test result was fixed before
the review. Repeated readings then have to agree. Track the earlier
replies and charge no progress for any repeated question.
-/
namespace Delegation.Elimination

def run (a : Test → Bool) : Plan → Bool
  | .answer v => v
  | .ask q l r => if a q then run a r else run a l

def Agrees (a b : Test → Bool) (qs : List Test) := ∀ q, q ∈ qs → a q = b q

def Truth (i : Nat) (t : Bool) (a : Test → Bool) := ∀ q, hits q i = true → a q = t

def Real (p : Pool) (qs : List Test) (log : Test → Bool) :=
  ∀ i v, Live p i v → Verified qs i v log

def Solves (p : Pool) (qs : List Test) (log : Test → Bool) (s : Plan) :=
  ∀ i v, Live p i v → ∀ a, Agrees a log qs → Truth i v a → run a s = v

variable {p : Pool} {s l r : Plan} {q : Test} {qs : List Test} {log : Test → Bool}
  {i : Nat} {t : Bool} {a : Test → Bool}

theorem sound (h : Wins i t s) (right : Truth i t a) : run a s = t := by
  induction s with
  | answer => exact h
  | ask q l r hl hr =>
    have v := h (a q) (right q)
    rw [run]
    split
    · rename_i hit; exact hr (by simpa [hit] using v)
    · rename_i hit; exact hl (by simpa [hit] using v)

theorem tight (clean : Clean p) (mem : Real p qs log) (h : Solves p qs log s) :
    cost p ≤ depth s := by
  induction s generalizing p qs log with
  | answer v =>
    have a : Good p (.answer v) := by
      intro i t live
      let o := fun q => if q ∈ qs then log q else t
      exact h i t live o (fun q m => by simp [o,m]) (fun q hit => by
        by_cases m : q ∈ qs
        · simp [o,m,mem i t live q m hit]
        · simp [o,m])
    exact necessary clean a
  | ask q l r hl hr =>
    rw [depth]
    by_cases asked : q ∈ qs
    · cases e : log q with
      | false =>
        have v : Solves p qs log l := by
          intro i t m a b h'
          simpa [run,b q asked,e] using h i t m a b h'
        have := hl clean mem v
        omega
      | true =>
        have v : Solves p qs log r := by
          intro i t m a b h'
          simpa [run,b q asked,e] using h i t m a b h'
        have := hr clean mem v
        omega
    · let extend := fun (b : Bool) (u : Test) => if u = q then b else log u
      have old (b : Bool) (u : Test) (m : u ∈ qs) : extend b u = log u := by
        simp [extend,show u ≠ q from fun e => asked (e ▸ m)]
      have cont (b : Bool) : Real (step p q b) (q::qs) (extend b) := by
        intro i t m u mu hit
        obtain ⟨live,eq⟩ := update.mp m
        rcases List.mem_cons.mp mu with rfl|inQ
        · simp [extend,eq hit]
        · rw [old _ _ inQ]; exact mem _ _ live _ inQ hit
      have small (b : Bool) : Solves (step p q b) (q::qs) (extend b) (if b then r else l) := by
        intro i t m a equal truth
        have eq : a q = b := by simpa [extend] using equal q List.mem_cons_self
        have skip : Agrees a log qs :=
          fun u mu => (equal u (List.mem_cons_of_mem _ mu)).trans (old b u mu)
        have endgame := h _ _ (update.mp m).1 a skip truth
        cases b <;> simpa [run,eq] using endgame
      have left := hl (clean_step clean q false) (cont false) (small false)
      have right := hr (clean_step clean q true) (cont true) (small true)
      have := lower clean q
      omega

def Static (n : Nat) (s : Plan) :=
  ∀ i, i < n → ∀ t a, Truth i t a → run a s = t

theorem fixed_reports (n d : Nat) (large : 3 ≤ n) :
    (∃ s, Static n s ∧ depth s ≤ d) ↔ n+n/2-1 ≤ d := by
  rw [← adaptive n d large,exact_value (simple n)]
  constructor
  · rintro ⟨s,h,le⟩
    have pri : Real (start n) [] (fun _ => true) := fun _ _ _ _ m => (List.not_mem_nil m).elim
    exact Nat.le_trans (tight (s := s) (simple n) pri
      (fun i t m a _ => h i ((from_start n i t).mp m) t a)) le
  · intro enough
    obtain ⟨ok,le⟩ := works (simple n) enough
    exact ⟨_,fun i l t _ truth => sound (ok i t ((from_start n i t).mpr l)) truth,le⟩

end Delegation.Elimination
