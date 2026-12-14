import Delegation.Batch
import Delegation.Storage

/-!
An adaptive team chooses the next frame length, encoder and message
budget after each public history. The frame boundary is chosen before
seeing its assignments. It must dispatch all remaining work by then.
A short report can be absorbed by old stock only finitely many times
on the critical public path.
-/
namespace Delegation.Frames
open Pareto Linear Balances Batch Settlement

variable {k n limit jobs bits : Nat}

def price (k n : Nat) := digits (fastChoose (n+k) k)
def total (k : Nat) (ns : List Nat) := Load.total ns (price k)
def Schedule (limit jobs : Nat) (ns : List Nat) :=
  ns.sum = jobs ∧ ∀ n, n ∈ ns → 0 < n ∧ n ≤ limit

theorem cost_iff (k n b : Nat) : price k n ≤ b ↔ choose (n+k) k ≤ 2^b := by
  rw [price,fastChoose_eq,digits_iff]

theorem cap (k n : Nat) : price k n ≤ n+k := by
  rw [cost_iff,← Bits.layer_size,← Bits.size (n+k)]
  exact List.length_filter_le _ _

inductive Program (k : Nat) where
  | done
  | frame (n b : Nat) (send : Events k n → Bits b) (pay : Bits b → Cost (k+1))
      (next : Bits b → Program k)

def Free (x : Cost (k+1)) (n : Nat) := plus x (spread (k+1) n)

def Handles : Program k → Nat → Nat → Nat → Cost (k+1) → Prop
  | .done,_,j,_,_ => j = 0
  | .frame n b s p a,L,j,d,x =>
    0 < n ∧ n ≤ L ∧ n ≤ j ∧ b ≤ d ∧
    ∀ w, mass (p (s w)) = k*n ∧ Le (plus (cost w) (p (s w))) (Free x n) ∧
      Handles (a (s w)) L (j-n) (d-b) (minus (Free x n) (plus (cost w) (p (s w))))

def Possible (k limit jobs bits : Nat) (x : Cost (k+1)) :=
  ∃ p, Handles p limit jobs bits x

def Hist (p : Program k) (limit jobs bits : Nat) (x : Cost (k+1)) :=
  (∃ y, Handles p limit jobs bits y) ∧
    ∀ i, ∃ y, y i ≤ x i ∧ Handles p limit jobs bits y

def loss (k n b : Nat) := if price k n ≤ b then 0 else 1

theorem width (k n b : Nat) :
    Lower (dispatch k n b) (n + loss k n b) := by
  let deflt : Events k n := ⟨List.replicate n 0,List.length_replicate⟩
  unfold loss
  split
  · exact fun _ => ⟨deflt,cost deflt,Nat.le_of_eq (length deflt).symm,
      fun _ => ⟨deflt,rfl,Nat.le_refl _⟩⟩
  · rename_i low
    obtain ⟨r,sharp⟩ := exists_sharp _ (bounded k n b) (write b) deflt
    have tooBig : ¬ Lasts (dispatch k n b) (zero _) := by
      rw [Batch.exact,← cost_iff]
      exact low
    rw [threshold _ sharp] at tooBig
    change ¬ k*n+r ≤ Load.total (List.finRange (k+1)) (fun _ => n) at tooBig
    rw [Sums.constant,List.length_finRange,Nat.succ_mul] at tooBig
    intro s
    obtain ⟨w,v,wide,hit⟩ := sharp.1 s
    exact ⟨w,v,by omega,hit⟩

theorem advance {b : Nat} {s : Events k n → Bits b} {p : Bits b → Cost (k+1)}
    {a : Bits b → Program k} {x : Cost (k+1)}
    (ok : Hist (.frame n b s p a) limit jobs bits x) :
    ∃ z y, Hist (a z) limit (jobs-n) (bits-b) y ∧ mass y + loss k n b ≤ mass x := by
  obtain ⟨w,v,tall,hit⟩ := width k n b s
  let z := s w
  let bill := plus v (p z)
  let y := minus (Free x n) bill
  obtain ⟨t,_,_,_,_,works⟩ := ok.1
  obtain ⟨full,_,after⟩ := works w
  have h (i : Fin (k+1)) : bill i ≤ Free x n i ∧
      ∃ u, u i ≤ y i ∧ Handles (a z) limit (jobs-n) (bits-b) u := by
    obtain ⟨u,eq,charge⟩ := hit i
    change s u = z at eq
    change v i ≤ cost u i at charge
    obtain ⟨t,small,_,_,_,_,valid⟩ := ok.2 i
    obtain ⟨_,paid,rest⟩ := valid u
    rw [eq] at paid rest
    have le := paid i
    simp only [Free,plus,spread] at le
    refine ⟨?_,_,?_,rest⟩
    · change v i + p z i ≤ x i + n
      omega
    · simp only [y,bill,minus,Free,plus,spread]; omega
  have eq := consume (p := Free x n) (q := bill) (fun i => (h i).1)
  have fee : mass (spread (k+1) n) = k*n+n := by
    change Load.total (List.finRange (k+1)) (fun _ => n) = _
    rw [Sums.constant,List.length_finRange,Nat.succ_mul]
  change mass y + mass (plus v (p (s w))) = mass (plus x (spread _ n)) at eq
  rw [add,full,add,fee] at eq
  exact ⟨z,y,⟨⟨_,after⟩,fun i => (h i).2⟩,by omega⟩

theorem extract {p : Program k} {x : Cost (k+1)}
    (ok : Hist p limit jobs bits x) : ∃ ns, Schedule limit jobs ns ∧
      total k ns ≤ bits + mass x * (limit+k) := by
  induction p generalizing jobs bits x with
  | done =>
    obtain ⟨_,h⟩ := ok.1
    change jobs = 0 at h
    exact ⟨[],⟨h.symm,by simp⟩,Nat.zero_le _⟩
  | frame n b s p a ih =>
    obtain ⟨_,pos,capN,room,afford,_⟩ := ok.1
    obtain ⟨z,y,next,le⟩ := advance ok
    obtain ⟨xs,⟨sum,good⟩,paid⟩ := ih z next
    refine ⟨n::xs,⟨by rw [List.sum_cons,sum]; omega,?_⟩,?_⟩
    · intro j mem
      exact (List.mem_cons.mp mem).elim (fun e => e.symm ▸ (And.intro pos capN)) (good j)
    · change price k n + total k xs ≤ _
      have h := Nat.mul_le_mul_right (limit+k) le
      rw [Nat.add_mul,loss] at h
      split at h
      · rw [Nat.zero_mul] at h; omega
      · rw [Nat.one_mul] at h; have := cap k n; omega

end Delegation.Frames
