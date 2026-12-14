import Delegation.Striping
import Delegation.Subset

/-! The two assignments have the same row and column coverage statistics. -/
namespace Delegation.First

def scope (s : Staff Nat) (n i : Nat) := ((List.range n).filter (s.view i)).length

theorem census {r m i : Nat} {color encode decode : Nat → Nat}
    (row : ∀ k, k < m → encode k < (r+1)*m ∧ color (encode k) = i ∧ decode (encode k) = k)
    (all : ∀ j, j < (r+1)*m → color j = i → decode j < m ∧ encode (decode j) = j) :
    scope (omissions r color) ((r+1)*m) i = r*m := by
  let v := (omissions r color).view i
  let tests := List.range ((r+1)*m)
  let except := tests.filter (fun j => !v j)
  have listed : ((List.range m).map encode).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_range (n := m)).imp_of_mem
    intro x y a b ne eq
    exact ne ((row x (List.mem_range.mp a)).2.2.symm.trans
      ((congrArg decode eq).trans (row y (List.mem_range.mp b)).2.2))
  have p : except.Perm ((List.range m).map encode) := by
    apply Subset.perm (List.filter_sublist.nodup List.nodup_range) listed
    intro j
    simp [except,tests,v,omissions]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨_,all _ a b⟩
    · rintro ⟨k,h,rfl⟩
      exact ⟨(row k h).1,(row k h).2.1⟩
  have len := p.length_eq
  rw [List.length_map,List.length_range] at len
  have count := Counting.split_length v tests
  change except.length + (tests.filter v).length = tests.length at count
  rw [len,show tests.length = (r+1)*m from List.length_range,Nat.succ_mul] at count
  change (tests.filter v).length = r*m
  omega

theorem group_size {r m i : Nat} (hm : 0 < m) (hi : i < r+1) :
    scope (grouped r m) ((r+1)*m) i = r*m := by
  apply census (encode := fun k => m*i+k) (decode := fun j => j % m)
  · intro k l
    have bound := Nat.mul_le_mul_left m hi
    rw [Nat.mul_succ m i,Nat.mul_comm m (r+1)] at bound
    exact ⟨by omega,by simp [Nat.mul_add_div hm,Nat.div_eq_of_lt l],
      by simp [Nat.mul_add_mod,Nat.mod_eq_of_lt l]⟩
  · intro j _ eq
    change j / m = i at eq
    exact ⟨Nat.mod_lt _ hm,by rw [← eq,Nat.add_comm,Nat.mod_add_div]⟩

theorem stripe_size {r m i : Nat} (hi : i < r+1) :
    scope (striped r) ((r+1)*m) i = r*m := by
  have p : 0 < r+1 := by omega
  apply census (encode := fun k => i+(r+1)*k) (decode := fun j => j / (r+1))
  · intro k l
    have bound := Nat.mul_le_mul_left (r+1) l
    rw [Nat.mul_succ] at bound
    exact ⟨by omega,by simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi],
      by simp [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hi]⟩
  · intro j l eq
    change j % (r+1) = i at eq
    exact ⟨(Nat.div_lt_iff_lt_mul p).mpr (by rwa [Nat.mul_comm]),
      by rw [← eq,Nat.mod_add_div]⟩

theorem readers {r j : Nat} {c : Nat → Nat} (h : c j < r+1) :
    ((omissions r c).people.filter (fun i => (omissions r c).view i j)).length = r := by
  let s := omissions r c
  let v := fun i => s.view i j
  have a : (s.people.filter (fun i => !v i)).Perm [c j] := by
    apply Subset.perm (List.filter_sublist.nodup List.nodup_range) (by simp)
    intro i
    simp [v,s,omissions]
    constructor
    · exact fun p => p.2.symm
    · rintro rfl; exact ⟨h,rfl⟩
  have b := Counting.split_length v s.people
  rw [a.length_eq,show s.people.length = r+1 from List.length_range] at b
  change 1 + (s.people.filter v).length = r+1 at b
  exact Nat.add_left_cancel (b.trans (Nat.add_comm _ _))

theorem nine_of_ten :
    (∀ i, i < 10 → scope (grouped 9 100) 1000 i = 900 ∧ scope (striped 9) 1000 i = 900) ∧
    (∀ j, j < 1000 →
      ((grouped 9 100).people.filter (fun i => (grouped 9 100).view i j)).length = 9 ∧
      ((striped 9).people.filter (fun i => (striped 9).view i j)).length = 9) := by
  exact ⟨fun _ h => ⟨group_size (m := 100) (r := 9) (by decide) h,
    stripe_size (m := 100) (r := 9) h⟩,fun j _ =>
      ⟨readers (c := (· / 100)) (by change j / 100 < 10; omega),
        readers (c := (· % 10)) (Nat.mod_lt _ (by decide))⟩⟩

end Delegation.First
