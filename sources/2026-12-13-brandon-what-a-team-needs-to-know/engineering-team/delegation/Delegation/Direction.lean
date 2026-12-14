import Delegation.Equality
import Delegation.Codebook

/-!
Direction matters. Count each person's messages separately, including
for protocols with arbitrary interleaving and early stopping. If a reader
can send at most b bits and receives at most c, the whole interaction
can be compiled into a one-way table of 2^b*c bits from the other side.
-/
namespace Delegation.Distributed

variable {W L A : Type} (w : Work W Bool L A)

def volume (x : W) (who : Bool) : Protocol Bool L A → Nat
  | .stop _ => 0
  | .ask q l r =>
    (if who = q.1 then 1 else 0) +
    if bit w q x then volume x who r else volume x who l

theorem relay_volume (x : W) (who sender : Bool) (n : Nat)
    (packet : L → Bits n) (k : Bits n → Protocol Bool L A) :
    volume w x who (relay sender n packet k) =
      (if who = sender then n else 0) + volume w x who (k (packet (w.view sender x))) := by
  induction n with
  | zero =>
    have eq : packet (w.view sender x) = () := Subsingleton.elim (α := Unit) _ _
    rw [eq]; simp [relay]
  | succ n ih =>
    simp only [relay,volume,bit,ih]
    generalize packet (w.view sender x) = pair
    change Bool × Bits n at pair
    rcases pair with ⟨b,rest⟩
    cases b <;> simp <;> split <;> omega

theorem charge_volume (x : W) (p : Protocol Bool L A) :
    charge w x p =
      volume w x false p * (w.extra false + 1) + volume w x true p * (w.extra true + 1) := by
  induction p with
  | stop _ => simp [charge,volume]
  | ask q l r hl hr =>
    rcases q with ⟨i,f⟩
    cases i <;> simp only [charge,volume,hl,hr] <;> split <;>
      simp [Nat.add_mul] <;> omega

/-- What the agent would send under each possible stream of reader
messages. Unused slots are padded. No actual reader view is required. -/
def replies (v : L) : Protocol Bool L A → (b c : Nat) → Bits b → Bits c
  | .stop _, _, c, _ => Bits.tab c (fun _ => false)
  | .ask (false,_) _ _, 0, c, _ => Bits.tab c (fun _ => false)
  | .ask (false,_) l r, b+1, c, (u,us) =>
    if u then replies v r b c us else replies v l b c us
  | .ask (true,_) _ _, _, 0, _ => ()
  | .ask (true,f) l r, b, c+1, us =>
    (f v, if f v then replies v r b c us else replies v l b c us)

def table (p : Protocol Bool L A) (b c : Nat) (v : L) : Bits (2^b*c) :=
  Bits.encodeTable b c (replies v p b c)

def Within (x : W) (p : Protocol Bool L A) (b c : Nat) :=
  volume w x false p ≤ b ∧ volume w x true p ≤ c

/-- The recipient sees the same output even if arbitrary functions of
entire private contexts were available at every point of the protocol. -/
theorem replies_suffice (x y : W) (view : w.view false x = w.view false y)
    (p : Protocol Bool L A) (b c : Nat)
    (fits : Within w x p b c)
    (same : replies (w.view true x) p b c = replies (w.view true y) p b c) :
    output w x p false = output w y p false := by
  induction p generalizing b c with
  | stop f => simp only [output,view]
  | ask q l r hl hr =>
    rcases q with ⟨who,f⟩
    cases who
    · cases b with
      | zero => simp [Within,volume] at fits
      | succ b =>
        simp only [Within,volume,bit,view] at fits
        simp only [output,bit,view]
        cases choose : f (w.view false y) with
        | false =>
          apply hl b c
          · simp [choose] at fits; unfold Within; omega
          · funext us
            exact congrFun same (false,us)
        | true =>
          apply hr b c
          · simp [choose] at fits; unfold Within; omega
          · funext us
            exact congrFun same (true,us)
    · cases c with
      | zero => simp [Within,volume] at fits
      | succ c =>
        have response (us : Bits b) := congrFun same us
        have head : f (w.view true x) = f (w.view true y) :=
          (Prod.mk.inj (response (Bits.tab b (fun _ => false)))).1
        simp only [Within,volume,bit] at fits
        simp only [output,bit,← head]
        cases choice : f (w.view true x) with
        | false =>
          apply hl b c
          · simp [choice] at fits; unfold Within; omega
          · funext us
            have h := response us
            simp [replies,← head,choice] at h
            exact (Prod.mk.inj h).2
        | true =>
          apply hr b c
          · simp [choice] at fits; unfold Within; omega
          · funext us
            have h := response us
            simp [replies,← head,choice] at h
            exact (Prod.mk.inj h).2

theorem sufficient_table (x y : W) (view : w.view false x = w.view false y)
    (p : Protocol Bool L A) (b c : Nat)
    (fits : Within w x p b c)
    (same : table p b c (w.view true x) = table p b c (w.view true y)) :
    output w x p false = output w y p false :=
  replies_suffice w x y view p b c fits (Bits.table_injective same)

end Delegation.Distributed
