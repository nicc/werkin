import Delegation.Mixed

/-!
A fixed successful run may probe irrelevant locations or repeat a
check. The subset inequalities still hold for time of first detection.
-/
namespace Delegation.Completion
open Load Subset
variable {X : Type} [DecidableEq X] (g : Suite X)
variable {xs ws : List X} {i : X}

theorem charge_tail (xs : List X) {j : X} (miss : j ∉ xs) (ws : List X) :
    total xs (price g (j::ws)) = total xs (price g ws) + total xs (fun a => fee g a (g.time j)) := by
  rw [← Sums.add]
  apply Sums.congr
  intro a mem
  have ne : j ≠ a := fun e => miss (e.symm ▸ mem)
  simp [price,fee,finish,ne,Nat.mul_add,Nat.add_comm]

theorem covered (clean : xs.Nodup) (inRun : xs ⊆ ws) :
    need g xs ≤ total xs (price g ws) := by
  induction ws generalizing xs with
  | nil =>
    have nil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun i hi => List.not_mem_nil (inRun hi))
    rw [nil,Completion.nil]
    exact Nat.zero_le _
  | cons j js ih =>
    by_cases here : j ∈ xs
    · have p := List.perm_cons_erase here
      obtain ⟨out,distinct⟩ := List.nodup_cons.mp (p.nodup clean)
      have sub : xs.erase j ⊆ js := by
        intro i hi
        have listed := p.symm.subset (List.mem_cons_of_mem _ hi)
        exact (List.mem_cons.mp (inRun listed)).resolve_left (fun e => out (e ▸ hi))
      have low := ih distinct sub
      rw [need_perm g p,Sums.perm p]
      change need g ([j] ++ xs.erase j) ≤ price g (j::js) j + total (xs.erase j) (price g (j::js))
      rw [join,one,charge_tail g _ out]
      have same : price g (j::js) j = fee g j (g.time j) := by simp [price,finish]
      have len : duration g [j] = g.time j := by simp [duration,total]
      rw [same,len]; omega
    · have sub : xs ⊆ js := fun _ hi => (List.mem_cons.mp (inRun hi)).resolve_left
        (fun e => here (e ▸ hi))
      rw [charge_tail g _ here]
      exact Nat.le_trans (ih clean sub) (Nat.le_add_right _ _)

theorem suite_floor (clean : xs.Nodup) (inRun : xs ⊆ ws) :
    duration g xs ≤ duration g ws := by
  induction ws generalizing xs with
  | nil =>
    have nil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun _ hi => List.not_mem_nil (inRun hi))
    rw [nil]; exact Nat.le_refl _
  | cons j js ih =>
    by_cases here : j ∈ xs
    · have p := List.perm_cons_erase here
      obtain ⟨out,distinct⟩ := List.nodup_cons.mp (p.nodup clean)
      have sub : xs.erase j ⊆ js := by
        intro i hi
        have listed := p.symm.subset (List.mem_cons_of_mem _ hi)
        exact (List.mem_cons.mp (inRun listed)).resolve_left (fun e => out (e ▸ hi))
      have eql : duration g xs = duration g (j::xs.erase j) := Sums.perm p _
      rw [eql]
      exact Nat.add_le_add_left (ih distinct sub) (g.time j)
    · have sub : xs ⊆ js := fun _ hi => (List.mem_cons.mp (inRun hi)).resolve_left
        (fun e => here (e ▸ hi))
      exact Nat.le_trans (ih clean sub) (Nat.le_add_left _ (g.time j))

theorem slow (live : xs ≠ []) (clean : xs.Nodup) (inRun : xs ⊆ ws) :
    ∃ i, i ∈ xs ∧ duration g xs ≤ finish g i ws := by
  induction ws generalizing xs with
  | nil =>
    exact (live (List.eq_nil_iff_forall_not_mem.mpr
      (fun _ hi => List.not_mem_nil (inRun hi)))).elim
  | cons j js ih =>
    by_cases here : j ∈ xs
    · have p := List.perm_cons_erase here
      obtain ⟨out,distinct⟩ := List.nodup_cons.mp (p.nodup clean)
      have sub : xs.erase j ⊆ js := by
        intro i hi
        have listed := p.symm.subset (List.mem_cons_of_mem _ hi)
        exact (List.mem_cons.mp (inRun listed)).resolve_left (fun e => out (e ▸ hi))
      have eql : duration g xs = g.time j + duration g (xs.erase j) := Sums.perm p _
      by_cases nil : xs.erase j = []
      · exact ⟨j,here,by rw [eql,nil]; simp [finish,duration,total]⟩
      obtain ⟨i,mem,high⟩ := ih nil distinct sub
      have ne : j ≠ i := fun e => out (e.symm ▸ mem)
      exact ⟨i,p.symm.subset (List.mem_cons_of_mem _ mem),by
        rw [eql,finish,if_neg ne]; exact Nat.add_le_add_left high _⟩
    · have sub : xs ⊆ js := fun _ hi => (List.mem_cons.mp (inRun hi)).resolve_left
        (fun e => here (e ▸ hi))
      obtain ⟨i,mem,h⟩ := ih live clean sub
      have ne : j ≠ i := fun e => here (e.symm ▸ mem)
      exact ⟨i,mem,by rw [finish,if_neg ne]; omega⟩

end Delegation.Completion
