import Delegation.Refute

namespace Delegation.Matching

inductive Result where
  | mismatched
  | unrestricted
  | splitAt (x : Nat)
  | impossibleAt (x : Nat)
  | needPairs (good bad : List (Nat × Nat))
  deriving Repr, DecidableEq

def diagnose (xs ys : List Nat) (d z : Nat) : Result :=
  if xs.length ≠ ys.length then .mismatched
  else if xs.length ≤ z then .unrestricted
  else match propose xs ys d z with
  | some a => .splitAt a
  | none => match refute xs ys d z with
    | some a => .impossibleAt a
    | none => .needPairs (exchange smallFirst smallFirst (xs.length-z) xs ys)
        (exchange largeFirst largeFirst (z+1) xs ys)

def Explains (xs ys : List Nat) (d z : Nat) : Result → Prop
  | .mismatched => xs.length ≠ ys.length
  | .unrestricted => xs.length = ys.length ∧ xs.length ≤ z ∧ SerialCap xs ys d z
  | .splitAt a => xs.length = ys.length ∧ Split xs ys d z a ∧ SerialCap xs ys d z
  | .impossibleAt a => xs.length = ys.length ∧ Obstruction xs ys d z a ∧ Impossible xs ys d z
  | .needPairs good bad =>
      Pairing xs ys good ∧ good.countP (Accepts (slow d)) ≤ z ∧
      Pairing xs ys bad ∧ z < bad.countP (Accepts (slow d))

/-- Both types of decisions and every returned explanation are sound.
An ambiguous output witnesses that neither universal decision is sound. -/
theorem diagnose_correct (xs ys : List Nat) (d z : Nat) :
    Explains xs ys d z (diagnose xs ys d z) := by
  unfold diagnose
  split
  · exact ‹xs.length ≠ ys.length›
  · have len : xs.length = ys.length := by omega
    split
    · rename_i le
      refine ⟨len,le,?_⟩
      intro ps pair
      have eq := pair.1.length_eq
      rw [List.length_map] at eq
      exact Nat.le_trans List.countP_le_length (by omega)
    · have risk : z < xs.length := by omega
      cases out : propose xs ys d z with
      | some t => exact ⟨len,propose_ok out,split_sound (propose_ok out)⟩
      | none =>
        cases bad : refute xs ys d z with
        | some t => exact ⟨len,refute_ok bad,obstruction_sound (refute_ok bad)⟩
        | none =>
          have pass := favorable_pair len ((refute_none _ _ _ _).mp bad)
          exact ⟨pass.1,pass.2,adversarial_pair len risk ((propose_none _ _ _ _).mp out)⟩

theorem examples :
    diagnose [4,4,9] [6,6,6] 10 1 = .splitAt 4 ∧
    diagnose [6,7,9] [5,6,6] 10 1 = .impossibleAt 6 ∧
    diagnose [1,9] [1,9] 10 0 = .needPairs [(1,9),(9,1)] [(9,9),(1,1)] := by
  refine ⟨by decide,by decide,?_⟩
  have s : [1,9].mergeSort smallFirst.le = [1,9] := by
    apply List.mergeSort_of_sorted; decide
  have l : [1,9].mergeSort largeFirst.le = [9,1] := by
    rw [List.mergeSort]
    simp [List.merge,largeFirst]
  unfold diagnose
  rw [if_neg (by decide),if_neg (by decide),
    show propose [1,9] [1,9] 10 0 = none by decide,show refute [1,9] [1,9] 10 0 = none by decide]
  simp only [exchange,s,l]
  rfl

end Delegation.Matching
