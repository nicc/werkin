import Delegation.SharedMemory

/-!
If the largest retained threshold is p, adding a new higher cutoff k
has a closed cost depending only on p. Threshold zero is a free sentinel.
-/
namespace Delegation.Thresholds
open Memory

theorem single (n k : Nat) (le : k ≤ n+1) :
    capacity n (only k) = choose (n+1) k := by
  let N : Numbering (Rolling.alarm n k) (capacity n (only k)) :=
    ⟨code n (only k),word n (only k),in_range _ _,fun _ => all_labels _ _,
     fun x y => by
       rw [same_code,Rolling.signature]
       simp [SameFor,only]⟩
  have a := (N.states (choose (n+1) k)).mp ((Rolling.states le _).mpr (Nat.le_refl _))
  have b := (Rolling.states le _).mp ((N.states _).mpr (Nat.le_refl _))
  omega

theorem local_counts (n : Nat) {K L : Keys} (agree : ∀ i, 0 < i → i ≤ n → K i = L i) :
    capacity n K = capacity n L := by
  induction n generalizing K L with
  | zero => rfl
  | succ n ih =>
    have e : active (n+1) K = active (n+1) L := by
      apply Bool.eq_iff_iff.mpr
      rw [active_iff,active_iff]
      constructor
      · rintro ⟨i,pos,le,h⟩
        exact ⟨i,pos,le,(agree i pos le).symm.trans h⟩
      · rintro ⟨i,pos,le,h⟩
        exact ⟨i,pos,le,(agree i pos le).trans h⟩
    have a := ih (K := K) (L := L) (fun i p b => agree i p (by omega))
    have b := ih (K := lower K) (L := lower L) (fun i _ bound => agree (i+1) (by omega) (Nat.succ_le_succ bound))
    rw [capacity,capacity,e,a,b]

def Last (K : Keys) (p : Nat) := (0 < p → K p = true) ∧ ∀ i, p < i → K i = false

theorem diagonal (n : Nat) : choose n n = 1 := by
  rw [← fastChoose_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [fastChoose,ih,Nat.mul_one,Nat.div_self (Nat.zero_lt_succ _)]

theorem first {n k : Nat} {K : Keys}
    (zero : Last K 0) (h : k ≤ n+1) :
    capacity n (Join K (only k)) + choose (n+1-k+0) 0 = capacity n K + choose (n+1) k := by
  have merge : capacity n (Join K (only k)) = capacity n (only k) :=
    local_counts _ (fun i pos _ => by simp [Join,zero.2 _ pos])
  have off : active n K = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,pos,_,hit⟩ := active_iff.mp h
    rw [zero.2 _ pos] at hit
    contradiction
  rw [merge,single _ _ h,dormant off,choose]
  omega

theorem last_lower {K : Keys} {p : Nat} (last : Last K (p+1)) : Last (lower K) p :=
  ⟨fun _ => last.1 (by omega),fun i lt => last.2 (i+1) (by omega)⟩

theorem additional (n : Nat) {p k : Nat} {K : Keys} (last : Last K p)
    (lt : p < k) (hi : k ≤ n+1) :
    capacity n (Join K (only k)) + choose (n+1-k+p) p =
      capacity n K + choose (n+1) k := by
  induction n generalizing K p k with
  | zero =>
    have : p = 0 := by omega
    subst p
    exact first last hi
  | succ n ih =>
    by_cases edge : k = n+2
    · subst k
      have eq : capacity (n+1) (Join K (only (n+2))) = capacity (n+1) K :=
        local_counts _ (fun i _ h => by simp [Join,only,show i ≠ n+2 by omega])
      rw [eq,Nat.sub_self,Nat.zero_add,diagonal,diagonal]
    cases p with
    | zero => exact first last hi
    | succ p =>
      cases k with
      | zero => omega
      | succ k =>
        have yes : active (n+1) K = true := active_iff.mpr
          ⟨p+1,by omega,by omega,last.1 (by omega)⟩
        have both : active (n+1) (Join K (only (k+1))) = true := by
          rw [active_union,yes]; rfl
        have l := ih last lt (by omega)
        have r := ih (last_lower last) (k := k) (by omega) (by omega)
        have low : lower (Join K (only (k+1))) = Join (lower K) (only k) := by
          funext i
          simp [lower,Join,only]
        have hi1 : n+1+1-(k+1)+(p+1) = n+1-k+p+1 := by omega
        have hi2 : n+1-(k+1)+(p+1) = n+1-k+p := by omega
        rw [hi2] at l
        rw [capacity,if_pos both,capacity.eq_2 K n,if_pos yes,low,hi1,
          choose.eq_3 (n+1-k+p) p,choose.eq_3 (n+1) k]
        omega

end Delegation.Thresholds
