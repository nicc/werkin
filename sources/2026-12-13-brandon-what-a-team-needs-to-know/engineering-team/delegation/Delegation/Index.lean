import Delegation.Direction

/-!
A person controls the question, an agent holds a private table of facts.
The person must decide the requested fact. Exact deterministic
bidirectional capacity, including arbitrary interaction.
-/
namespace Delegation.Index
open Distributed

abbrev Case (n : Nat) := Fin n × Bits n
abbrev Local (n : Nat) := Nat × Bits n
abbrev Exchange (n : Nat) := Protocol Bool (Local n) Bool

def work (n : Nat) : Work (Case n) Bool (Local n) Bool where
  view i x := if i then (0,x.2) else (x.1.val,Bits.tab n (fun _ => false))
  joint x out := out false == Bits.peek n x.2 x.1.val
  extra _ := 0

def Reads (n b c : Nat) (p : Exchange n) :=
  ∀ x, output (work n) x p false = Bits.peek n x.2 x.1.val ∧ Within (work n) x p b c

theorem necessary {n b c : Nat} {p : Exchange n} (ok : Reads n b c p) :
    n ≤ 2^b*c := by
  let row := fun x : Bits n => table p b c (0,x)
  have inj : (Bits.all n).Pairwise (fun x y => row x ≠ row y) := by
    apply (Bits.distinct n).imp
    intro x y ne same
    apply ne
    apply Bits.ext
    intro i hi
    let j : Fin n := ⟨i,hi⟩
    have equal := sufficient_table (work n) (j,x) (j,y) rfl p b c (ok (j,x)).2 same
    rw [(ok (j,x)).1,(ok (j,y)).1] at equal
    exact equal
  have lower := Bits.injection_bound row inj
  rw [Bits.size] at lower
  exact Counting.two_reflect lower

def query (n b c : Nat) : Exchange n :=
  relay false b (fun v => Bits.code b (v.1/c)) (fun group =>
    relay true c
      (fun v => Bits.tab c (fun j => Bits.peek n v.2 (c * Bits.value b group + j)))
      (fun block => .stop (fun _ v => Bits.peek c block (v.1%c))))

theorem query_volumes (n b c : Nat) (x : Case n) :
    volume (work n) x false (query n b c) = b ∧
    volume (work n) x true (query n b c) = c := by
  unfold query
  simp only [relay_volume,volume]
  simp

theorem query_reads {n b c : Nat} (room : n ≤ 2^b*c) : Reads n b c (query n b c) := by
  intro x
  obtain ⟨h1,h2⟩ := query_volumes n b c x
  refine ⟨?_,by unfold Within; omega⟩
  have i := x.1.isLt
  have pos : 0 < c := by
    by_cases h : c = 0
    · rw [h,Nat.mul_zero] at room
      omega
    · omega
  have group : x.1.val / c < 2^b :=
    (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le i room)
  unfold query
  rw [relay_output,relay_output]
  simp only [output,work,if_true,Bool.false_eq_true,if_false]
  rw [Bits.peek_tab _ _ (Nat.mod_lt _ pos),Bits.value_code b group,Nat.div_add_mod]

theorem frontier (n b c : Nat) :
    (∃ p, Reads n b c p) ↔ n ≤ 2^b*c :=
  ⟨fun ⟨_,ok⟩ => necessary ok,fun room => ⟨_,query_reads room⟩⟩

theorem exact_responses (n b c : Nat) :
    ((∃ p, Reads n b c p) ∧ ¬ ∃ p, Reads n b (c-1) p) ↔
    2^b*(c-1) < n ∧ n ≤ 2^b*c := by
  rw [frontier,frontier]
  omega

theorem cases_4096 :
    (∃ p, Reads 4096 0 4096 p) ∧ ¬ (∃ p, Reads 4096 0 4095 p) ∧
    (∃ p, Reads 4096 4 256 p) ∧ ¬ (∃ p, Reads 4096 4 255 p) ∧
    (∃ p, Reads 4096 8 16 p) ∧ ¬ (∃ p, Reads 4096 8 15 p) ∧
    (∃ p, Reads 4096 12 1 p) ∧ ¬ (∃ p, Reads 4096 12 0 p) := by
  simp only [frontier]
  decide

end Delegation.Index
