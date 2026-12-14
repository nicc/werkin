import Delegation.Cells

/-!
Recover a short list of senders out of an arbitrary adaptive public
protocol. The charged records are all realized. At most one record
from each round is used to continue the distinguished conversation.
-/
namespace Delegation.First
open Signed

variable {I M : Type} {s : Staff I} {p : Protocol I M} {a : Run}
  {d t c : Nat} {xs ys zs : List Run} {w : Run → Int}

structure Extras (s : Staff I) (p : Protocol I M) (t : Nat) (a : Run)
    (cost : Nat) (zs : List Run) : Prop where
  count : cost ≤ zs.length
  each : zs.Pairwise (Different s p t)
  other : ∀ z, z ∈ zs → Different s p t z a

theorem peel_one {r : Nat} (sep : ys.Pairwise (Different s p t))
    (len : 2^r ≤ ys.length) (a : Run) :
    ∃ zs, zs ⊆ ys ∧ Extras s p t a (fee r) zs := by
  classical
  let keep := fun x => decide (Different s p t x a)
  refine ⟨ys.filter keep,List.filter_sublist.subset,?_,sep.filter _,
    fun z m => of_decide_eq_true (List.mem_filter.mp m).2⟩
  have small : (ys.filter fun x => !keep x).length ≤ 1 := by
    apply Counting.same_label ()
    apply (sep.filter _).imp_of_mem
    intro x y xm ym ne _
    have e (z : Run) (m : z ∈ ys.filter (fun x => !keep x)) : Same s p t z a := by
      simpa [keep,Different] using (List.mem_filter.mp m).2
    exact ne (chain (e x xm) (sym (e y ym)))
  have := Counting.split_length keep ys
  unfold fee; omega

theorem add_round {cost r : Nat} (past : Extras s p t a cost zs)
    (future : Extras s p (t+1) a (fee r) ys) (old : ys ⊆ prefixCell s p t a xs) :
    Extras s p (t+1) a (fee r + cost) (ys ++ zs) := by
  have short := Nat.le_succ t
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add future.count past.count,?_,?_⟩
  · refine List.pairwise_append.mpr ⟨future.each,past.each.imp ?_,?_⟩
    · exact fun {_ _} ne eq => ne (First.restrict eq short)
    · intro y my z mz eq
      exact past.other _ mz (sym (chain (inside.mp (old my)).2 (First.restrict eq short)))
  · intro z m
    rcases List.mem_append.mp m with m|m
    · exact future.other _ m
    · exact fun e => past.other _ m (First.restrict e short)

/-- The signed mass of a whole conversation can be witnessed by a
predicate of selected actors' raw views within the original universe. -/
theorem compress_record (loc : Local s p d) (le : t ≤ d)
    (live : mass w (prefixCell s p t a xs) ≠ 0) :
    ∃ js bs, js ⊆ s.people ∧ bs.length = t ∧ bs.sum = js.length ∧
      (∃ g : Run → Bool, Reads s js g ∧ mass (mask w g) xs ≠ 0) ∧
      ∃ zs, Extras s p t a (records bs) zs := by
  classical
  induction t generalizing w with
  | zero =>
    have h : prefixCell s p 0 a xs = xs := by
      apply List.filter_eq_self.mpr
      exact fun _ _ => decide_eq_true (fun _ l => (Nat.not_lt_zero _ l).elim)
    rw [h] at live
    refine ⟨[],[],List.nil_subset _,rfl,rfl,⟨fun _ => true,fun _ _ _ => rfl,?_⟩,
      [],Nat.le_refl _,by simp,by simp⟩
    simpa [mask] using live
  | succ t ih =>
    obtain ⟨js,m,f,uses,h,ys,sub,sep,size⟩ := pullback loc le live
    obtain ⟨zs,incl,new⟩ := peel_one sep size a
    obtain ⟨is,bs,b,len,cnt,⟨g,r,wit⟩,us,past⟩ := ih (by omega) h
    refine ⟨js++is,js.length :: bs,List.append_subset.mpr ⟨m,b⟩,by simp [len],
      by simp [cnt],⟨fun x => f x && g x,?_,?_⟩,
      _,add_round past new (List.Subset.trans incl sub)⟩
    · intro x y agree
      exact congr (congrArg Bool.and (uses x y (fun i hi => agree i (List.mem_append.mpr (.inl hi)))))
        (r x y (fun i hi => agree i (List.mem_append.mpr (.inr hi))))
    · have eq : mask (mask w f) g = mask w (fun x => f x && g x) := by
        funext x
        cases h : g x <;> simp [mask,h]
      rwa [← eq]

theorem extract_senders (loc : Local s p d) (lim : Limit s p d c)
    (live : mass w (prefixCell s p d a xs) ≠ 0) :
    ∃ js, js ⊆ s.people ∧ minimum d js.length ≤ c ∧
      ∃ g : Run → Bool, Reads s js g ∧ mass (mask w g) xs ≠ 0 := by
  obtain ⟨js,bs,m,l,e,h,zs,extra⟩ := compress_record loc (Nat.le_refl _) live
  have cases : (a::zs).Pairwise (Different s p d) :=
    List.pairwise_cons.mpr ⟨fun z mz eq => extra.other _ mz (sym eq),extra.each⟩
  have b := lim _ cases
  rw [List.length_cons] at b
  have := extra.count
  have := optimum bs l e
  exact ⟨js,m,by omega,h⟩

end Delegation.First
