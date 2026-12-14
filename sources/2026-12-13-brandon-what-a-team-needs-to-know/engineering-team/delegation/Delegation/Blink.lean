import Delegation.Repair

/-!
Erase the lead-time labels, preserving the guarantee that at least
one of the r+1 identical pulses arrives in every cycle. The distinction
between waiting to see a pulse and counting down after one now matters.
-/
namespace Delegation.Blink
open Notice Beacon

def blind {M : Type} (a : Reader M) : Device M where
  act s x := a.emit s x.isSome
  next s x := a.move s x.isSome

variable {M : Type} {a : Reader M} {s : M} {n r : Nat}

theorem silence {w : Wave} (s : M) (j i : Nat) (h : ∀ t, t < i → w (j+t) = none) :
    run (blind a) s w (j+i) = silent a (run (blind a) s w j) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,run,h i (by omega),ih (fun t lt => h _ (by omega))]
    rfl

theorem plus (a : Reader M) (s : M) (i j : Nat) :
    silent a (silent a s i) j = silent a s (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun v => a.move v false) ih

theorem before {w : Wave} {j : Nat} (miss : ∀ i, i < j → w i = none) :
    run (blind a) s w j = silent a s j := by
  simpa using (silence (a := a) (w := w) s 0 j (fun i hi => by simpa using miss i hi))

theorem when_alone (ok : Works n r (blind a) s) (size : r ≤ n)
    {j : Nat} (inTime : j ≤ r) :
    a.emit (silent a s j) true = decide (j = r) ∧
    ∀ t, j+1+t ≤ n → a.emit (silent a (a.move (silent a s j) true) t) false =
      decide (j+1+t = r) := by
  have hit := ok _ (exactly_one inTime)
  have first : run (blind a) s (single r j) j = silent a s j :=
    before (fun i lo => by simp [single,show i ≠ j by omega])
  have now : single r j j = some (r-j) := by simp [single]
  constructor
  · have h := hit j (by omega)
    rw [first,now] at h
    exact h
  · intro t le
    have absent (i : Nat) : single r j (j+1+i) = none :=
      by simp [single,show j+1+i ≠ j by omega]
    have h := hit _ le
    rw [absent,silence (a := a) s (j+1) t (fun i _ => absent i),run,first,now] at h
    exact h

theorem distinguish_before (ok : Works n r (blind a) s) (size : r ≤ n)
    {i j : Nat} (lt : i < j) (hi : j ≤ r) :
    silent a s i ≠ silent a s j := by
  intro same
  have l := when_alone ok size (show i ≤ r by omega)
  have u := when_alone ok size hi
  by_cases now : j = r
  · have h := l.1
    rw [same,u.1,decide_eq_true now,decide_eq_false (by omega)] at h
    contradiction
  · have h := l.2 (r-1-j) (by omega)
    rw [same,u.2 _ (by omega),decide_eq_true (by omega : j+1+(r-1-j)=r),
      decide_eq_false (by omega)] at h
    contradiction

theorem distinguish_after (ok : Works n r (blind a) s) (size : r ≤ n)
    {i j : Nat} (lt : i < j) (hi : j < r) :
    silent a (a.move s true) i ≠ silent a (a.move s true) j := by
  intro same
  have emit (t : Nat) (lo : t < r) :
      a.emit (silent a (a.move s true) t) false = decide (0+1+t=r) :=
    (when_alone ok size (Nat.zero_le _)).2 t (by omega)
  have h := emit (i+(r-1-j)) (by omega)
  rw [same_future same (r-1-j),emit _ (by omega),
    decide_eq_true (by omega : 0+1+(j+(r-1-j))=r),decide_eq_false (by omega)] at h
  contradiction

theorem late (ok : Always n r (blind a) s) :
    let s' := run (blind a) s (single r r) (n+1)
    Works n r (blind a) s' := by
  intro s' w valid i inside
  let seq : Nat → Wave := fun j => if j = 0 then single r r else w
  have every (j : Nat) : Legal r (seq j) := by
    unfold seq
    split
    · exact exactly_one (Nat.le_refl _)
    · exact valid
  exact ok seq every 1 i inside

/-- An adversary delays the next pulse until the last legal slot.
There are n consecutive zeros after the previous cleanup. -/
theorem stretch (ok : Always n r (blind a) s) (size : r ≤ n) :
    ∃ v, (∀ i, i < n → a.emit (silent a v i) false = false) ∧
      Works n r (blind a) (silent a v (n-r)) := by
  let first := single r r
  let v := run (blind a) s first (r+1)
  let next := run (blind a) s first (n+1)
  have after (d : Nat) : first (r+1+d) = none :=
    by simp [first,single,show r+1+d ≠ r by omega]
  have link : next = silent a v (n-r) := by
    unfold next v
    rw [show n+1 = r+1+(n-r) by omega]
    exact silence s _ _ (fun d _ => after d)
  have second : Works n r (blind a) next := late ok
  refine ⟨v,?_,by rwa [← link]⟩
  intro i hi
  by_cases recent : i < n-r
  · have h := one_cycle ok first (exactly_one (Nat.le_refl _)) (r+1+i) (by omega)
    rw [after,silence (a := a) s (r+1) i (fun d _ => after d),decide_eq_false (by omega)] at h
    exact h
  · let j := i-(n-r)
    have early : j < r := by unfold j; omega
    have h := second first (exactly_one (Nat.le_refl _)) j (by omega)
    have miss (d : Nat) (lt : d < r) : first d = none := by simp [first,single,show d ≠ r by omega]
    rw [miss j early,before (fun d lt => miss d (by omega)),link,plus,
      show n-r+j = i by unfold j; omega,decide_eq_false (by omega)] at h
    exact h

end Delegation.Blink
