import Delegation.Distributed
import Delegation.Counting

/-!
Without a trusted global reader, every transmitted bit is the function
of one participant's local view and the preceding public transcript.
Equal transcripts therefore survive mixing compatible private views.
-/
namespace Delegation.Distributed

variable {W I L A : Type} (w : Work W I L A)

/-- The entire run is public once every worker's view is fixed. -/
theorem rectangle {x y z : W} {p : Protocol I L A}
    (talk : transcript w x p = transcript w y p)
    (mix : ∀ i, w.view i z = w.view i x ∨ w.view i z = w.view i y) :
    transcript w x p = transcript w z p := by
  induction p with
  | stop a => rfl
  | ask q l r il ir =>
    simp only [transcript,List.cons.injEq] at talk
    have eq : bit w q x = bit w q z := by
      rcases mix q.1 with hx|hy
      · exact congrArg q.2 hx.symm
      · exact talk.1.trans (congrArg q.2 hy.symm)
    simp only [transcript,← eq]
    rw [← talk.1] at talk
    cases e : bit w q x
    · simp [e] at talk
      simp [il talk]
    · simp [e] at talk
      simp [ir talk]

theorem length_le_charge (p : Protocol I L A) (x : W) :
    (transcript w x p).length ≤ charge w x p := by
  induction p with
  | stop a => exact Nat.le_refl _
  | ask q l r il ir =>
    cases h : bit w q x <;> simp [transcript,charge,h] <;> omega

/-- The bound is on paths that really occur, not on unreachable leaves.
It holds for variable-length interactive protocols without a separate
free termination signal. -/
theorem capacity (p : Protocol I L A) (xs : List W) (b : Nat)
    (unique : xs.Pairwise (fun x y => transcript w x p ≠ transcript w y p))
    (short : ∀ x, x ∈ xs → (transcript w x p).length ≤ b) : xs.length ≤ 2^b := by
  induction p generalizing xs b with
  | stop a =>
    have one := Counting.same_label ([] : List Bool) unique
    exact Nat.le_trans one (Nat.two_pow_pos _)
  | ask q l r il ir =>
    cases b with
    | zero =>
      cases xs with
      | nil => simp
      | cons x xs =>
        have := short x List.mem_cons_self
        simp [transcript] at this
    | succ n =>
      let no := fun x => !bit w q x
      let yes := bit w q
      have neg (x : W) (h : x ∈ xs.filter no) : bit w q x = false := by
        simpa [no] using (List.mem_filter.mp h).2
      have pos (x : W) (h : x ∈ xs.filter yes) : bit w q x = true :=
        (List.mem_filter.mp h).2
      have left : (xs.filter no).length ≤ 2^n := by
        apply il
        · apply (List.Pairwise.filter no unique).imp_of_mem
          intro x y hx hy ne
          simpa [transcript,neg x hx,neg y hy] using ne
        · intro x hx
          simpa [transcript,neg x hx] using short x (List.mem_filter.mp hx).1
      have right : (xs.filter yes).length ≤ 2^n := by
        apply ir
        · apply (List.Pairwise.filter yes unique).imp_of_mem
          intro x y hx hy ne
          simpa [transcript,pos x hx,pos y hy] using ne
        · intro x hx
          simpa [transcript,pos x hx] using short x (List.mem_filter.mp hx).1
      have size : (xs.filter no).length + (xs.filter yes).length = xs.length :=
        Counting.split_length yes xs
      rw [Nat.pow_succ]
      omega

/-- A family acts as a fooling set if mixing any two cases can invalidate
the local output required by one of them. -/
def Trap (x y : W) : Prop :=
  ∃ z, (∀ i, w.view i z = w.view i x ∨ w.view i z = w.view i y) ∧
    ∃ i, w.view i z = w.view i x ∧
      ∀ a b, w.joint x a = true → w.joint z b = true → a i ≠ b i

theorem trap_distinct {p : Protocol I L A} {x y : W} (h : Trap w x y)
    (ok : ∀ z, w.joint z (output w z p) = true) :
    transcript w x p ≠ transcript w y p := by
  intro talk
  obtain ⟨z,mix,i,same,required⟩ := h
  exact required _ _ (ok x) (ok z) (identical_inputs w (rectangle w talk mix) same.symm)

theorem fooling_bound {p : Protocol I L A} {xs : List W} {b : Nat}
    (traps : xs.Pairwise (Trap w))
    (ok : ∀ z, w.joint z (output w z p) = true)
    (short : ∀ x, x ∈ xs → charge w x p ≤ b) :
    xs.length ≤ 2^b := by
  apply capacity w p xs b
  · exact traps.imp (fun h => trap_distinct w h ok)
  · exact fun x mem => Nat.le_trans (length_le_charge w p x) (short x mem)

end Delegation.Distributed
