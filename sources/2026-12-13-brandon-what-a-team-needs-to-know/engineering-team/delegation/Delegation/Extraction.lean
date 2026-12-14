import Delegation.CellMass

/-!
If one complete public answer has nonzero signed mass, some predicate
of k of its coordinates has nonzero mass, and at least 2^k distinct
complete answers occur. This also works for unbounded alphabets.
-/
namespace Delegation.Signed

variable {I X M : Type} (v : I → X → M)

def Match (is : List I) (x y : X) := ∀ i, i ∈ is → v i x = v i y

def Uses (is : List I) (g : X → Bool) := ∀ x y, Match v is x y → g x = g y

def channel [DecidableEq M] (is : List I) : Classes X where
  same x y := is.all (fun i => decide (v i x = v i y))
  self _ := List.all_eq_true.mpr fun _ _ => decide_eq_true rfl
  rev _ _ h := List.all_eq_true.mpr fun i m =>
    decide_eq_true (of_decide_eq_true (List.all_eq_true.mp h i m)).symm
  cat _ _ _ h g := List.all_eq_true.mpr fun i m =>
    decide_eq_true ((of_decide_eq_true (List.all_eq_true.mp h i m)).trans
      (of_decide_eq_true (List.all_eq_true.mp g i m)))

theorem channel_eq [DecidableEq M] {is : List I} {x y : X} :
    (channel v is).same x y = true ↔ Match v is x y := by
  simp [channel,Match]

variable (is : List I) (w : X → Int)

def Witness (xs : List X) :=
  ∃ js : List I, js ⊆ is ∧ ∃ f : X → Bool, Uses v js f ∧ mass w (xs.filter f) ≠ 0 ∧
    ∃ ys : List X, ys ⊆ xs ∧ ys.Pairwise (fun a b => ¬ Match v is a b) ∧ 2^js.length ≤ ys.length

theorem combine {xs : List X} {i : I} (m : i ∈ is) {test : X → Bool}
    (localTest : ∀ x y, v i x = v i y → test x = test y)
    (a : Witness v is w (xs.filter test))
    (b : Witness v is w (xs.filter (fun x => !test x))) :
    Witness v is w xs := by
  obtain ⟨u,us,g,gu,ga,ys,ysub,yp,ylen⟩ := a
  obtain ⟨z,zs,h,hz,hb,ws,wsub,wp,wlen⟩ := b
  have claim : (ys ++ ws).Pairwise (fun a b => ¬ Match v is a b) := by
    refine List.pairwise_append.mpr ⟨yp,wp,?_⟩
    intro x mx y my eq
    have t := (List.mem_filter.mp (ysub mx)).2
    have f := (List.mem_filter.mp (wsub my)).2
    simp [← localTest x y (eq _ m),t] at f
  have sub : ys ++ ws ⊆ xs := by
    intro x mx
    rcases List.mem_append.mp mx with l|r
    · exact (List.mem_filter.mp (ysub l)).1
    · exact (List.mem_filter.mp (wsub r)).1
  rcases Nat.le_total u.length z.length with l|l
  · refine ⟨i::u,List.cons_subset.mpr ⟨m,us⟩,fun x => g x && test x,?_,?_,_,sub,claim,?_⟩
    · intro x y eq
      dsimp
      rw [gu x y (fun j h => eq j (List.mem_cons_of_mem _ h)),localTest x y (eq _ List.mem_cons_self)]
    · rwa [List.filter_filter] at ga
    · rw [List.length_cons,Nat.pow_succ,List.length_append]
      have := Counting.two_mono l
      omega
  · refine ⟨i::z,List.cons_subset.mpr ⟨m,zs⟩,fun x => h x && !test x,?_,?_,_,sub,claim,?_⟩
    · intro x y eq
      dsimp
      rw [hz x y (fun j h => eq j (List.mem_cons_of_mem _ h)),localTest x y (eq _ List.mem_cons_self)]
    · rwa [List.filter_filter] at hb
    · rw [List.length_cons,Nat.pow_succ,List.length_append]
      have := Counting.two_mono l
      omega

theorem extract [DecidableEq M] {xs : List X} {z : X}
    (live : mass w (xs.filter ((channel v is).same z)) ≠ 0) :
    Witness v is w xs := by
  by_cases e : mass w xs = 0
  · obtain ⟨u,mu,mismatch,cell⟩ := another (channel v is) w live e
    obtain ⟨i,m,ne⟩ := List.all_eq_false.mp mismatch
    have bad := of_decide_eq_false (eq_false_of_ne_true ne)
    let test := fun x => decide (v i x = v i z)
    obtain ⟨x,h,_⟩ := nonzero live
    have tx : test x = true :=
      decide_eq_true (((channel_eq _).mp (List.mem_filter.mp h).2) i m).symm
    have tu : test u = false := decide_eq_false (Ne.symm bad)
    have lt := shrinking (f := test) mu tu
    have lb := shrinking (f := fun x => !test x) (List.mem_filter.mp h).1 (by simp [tx])
    have a : mass w ((xs.filter test).filter ((channel v is).same z)) ≠ 0 := by
      rw [strip]
      · exact live
      · exact fun y _ yes => decide_eq_true (((channel_eq _).mp yes) i m).symm
    have b : mass w ((xs.filter (fun x => !test x)).filter ((channel v is).same u)) ≠ 0 := by
      rw [strip]
      · exact cell
      · intro y _ yes
        have eq := ((channel_eq _).mp yes) i m
        simp [test,← eq,Ne.symm bad]
    exact combine v is w m (test := test) (by intros; simp_all only [test])
      (extract a) (extract b)
  · obtain ⟨x,m,_⟩ := nonzero e
    refine ⟨[],List.nil_subset _,fun _ => true,fun _ _ _ => rfl,?_,
      [x],(List.singleton_sublist.mpr m).subset,by simp,by simp⟩
    rwa [List.filter_eq_self.mpr (fun _ _ => rfl)]
termination_by xs.length
decreasing_by
  · exact lt
  · exact lb

end Delegation.Signed
