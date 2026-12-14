import Std

/-!
Two independent histograms. How many paired observations can satisfy
a monotone predicate? A constructive matching theorem with two-cut
certificates. The supplied order puts the easiest values first.
-/
namespace Delegation.Matching

structure Rank (X : Type) where
  le : X → X → Bool
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  total : ∀ a b, (le a b || le b a) = true

variable {X Y : Type}

def earlier (r : Rank X) (x : X) (xs : List X) := xs.countP (fun z => !(r.le x z))

theorem earlier_bound (r : Rank X) {xs : List X}
    (sorted : xs.Pairwise (fun a b => r.le a b = true)) {i : Nat} (hi : i < xs.length) :
    earlier r xs[i] xs ≤ i := by
  have tail : (xs.drop i).countP (fun z => !(r.le xs[i] z)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_drop]
    have bound : i+j < xs.length := by rw [List.length_drop] at hj; omega
    have after : r.le xs[i] xs[i+j] = true := by
      cases j with
      | zero => simpa using r.total xs[i] xs[i]
      | succ j =>
        exact List.pairwise_iff_getElem.mp sorted i _ hi _ (by omega)
    simp [after]
  have count := List.countP_append (p := fun z => !(r.le xs[i] z))
    (l₁ := xs.take i) (l₂ := xs.drop i)
  rw [List.take_append_drop,tail,Nat.add_zero] at count
  unfold earlier
  rw [count]
  exact Nat.le_trans List.countP_le_length (by rw [List.length_take]; omega)

def Pairing (xs : List X) (ys : List Y) (ps : List (X × Y)) : Prop :=
  (ps.map Prod.fst).Perm xs ∧ (ps.map Prod.snd).Perm ys

def align (m : Nat) (xs : List X) (ys : List Y) : List (X × Y) :=
  (xs.take m).zip (ys.take m).reverse ++ (xs.drop m).zip (ys.drop m)

theorem align_perm (m : Nat) {xs : List X} {ys : List Y} (len : xs.length = ys.length) :
    Pairing xs ys (align m xs ys) := by
  have head : (xs.take m).length = (ys.take m).reverse.length := by simp [len]
  have tail : (xs.drop m).length = (ys.drop m).length := by simp [len]
  unfold align Pairing
  constructor
  · rw [List.map_append,List.map_fst_zip (Nat.le_of_eq head),
        List.map_fst_zip (Nat.le_of_eq tail),List.take_append_drop]
  · rw [List.map_append,List.map_snd_zip (Nat.le_of_eq head.symm),
        List.map_snd_zip (Nat.le_of_eq tail.symm)]
    exact ((ys.take m).reverse_perm.append_right (ys.drop m)).trans
      (by rw [List.take_append_drop])

def exchange (r : Rank X) (s : Rank Y) (m : Nat) (xs : List X) (ys : List Y) :=
  align m (xs.mergeSort r.le) (ys.mergeSort s.le)

theorem exchange_perm (r : Rank X) (s : Rank Y) (m : Nat) {xs : List X} {ys : List Y}
    (len : xs.length = ys.length) : Pairing xs ys (exchange r s m xs ys) := by
  have x := List.mergeSort_perm xs r.le
  have y := List.mergeSort_perm ys s.le
  have pair := align_perm m (x.length_eq.trans (len.trans y.length_eq.symm))
  exact ⟨pair.1.trans x,pair.2.trans y⟩

def Accepts (p : X → Y → Bool) (z : X × Y) := p z.1 z.2

def Closed (r : Rank X) (s : Rank Y) (p : X → Y → Bool) :=
  ∀ x y u v, r.le x u = true → s.le y v = true → p u v = true → p x y = true

def Room (r : Rank X) (s : Rank Y) (p : X → Y → Bool)
    (xs : List X) (ys : List Y) (m : Nat) :=
  ∀ x y, p x y = false → m ≤ earlier r x xs + earlier s y ys

theorem cut_bound {r : Rank X} {s : Rank Y} {p : X → Y → Bool} (closed : Closed r s p)
    (ps : List (X × Y)) (x : X) (y : Y) (reject : p x y = false) :
    ps.countP (Accepts p) ≤ earlier r x (ps.map Prod.fst) + earlier s y (ps.map Prod.snd) := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons z ps ih =>
    obtain ⟨u,v⟩ := z
    have bad := closed x y u v
    unfold earlier at *
    rw [List.map_cons,List.map_cons,List.countP_cons,List.countP_cons,List.countP_cons]
    cases h : r.le x u <;> cases k : s.le y v <;> cases a : p u v <;>
      simp [Accepts,h,k,a,reject] at bad ih ⊢ <;> omega

theorem earlier_perm {xs ys : List X} (h : xs.Perm ys) (r : Rank X) (x : X) :
    earlier r x xs = earlier r x ys := h.countP_congr (by intro _ _; rfl)

theorem enough {r : Rank X} {s : Rank Y} {p : X → Y → Bool} {xs : List X} {ys : List Y}
    {m : Nat} (len : xs.length = ys.length) (size : m ≤ xs.length)
    (room : Room r s p xs ys m) : m ≤ (exchange r s m xs ys).countP (Accepts p) := by
  let as := xs.mergeSort r.le
  let bs := ys.mergeSort s.le
  let ps := (as.take m).zip (bs.take m).reverse
  have permA : as.Perm xs := List.mergeSort_perm _ _
  have permB : bs.Perm ys := List.mergeSort_perm _ _
  have la : (as.take m).length = m := by
    rw [List.length_take,permA.length_eq,Nat.min_eq_left size]
  have lb : (bs.take m).length = m := by
    rw [List.length_take,permB.length_eq,← len,Nat.min_eq_left size]
  have lp : ps.length = m := by simp [ps,la,lb]
  have all : ps.countP (Accepts p) = ps.length := by
    apply List.countP_eq_length.mpr
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    dsimp only [ps,Accepts]
    rw [List.getElem_zip,List.getElem_reverse,List.getElem_take,List.getElem_take]
    have ia : i < as.length := by rw [permA.length_eq]; omega
    have ib : (bs.take m).length - 1 - i < bs.length := by rw [permB.length_eq]; omega
    have ca := earlier_bound r (List.sorted_mergeSort r.trans r.total xs) ia
    have cb := earlier_bound s (List.sorted_mergeSort s.trans s.total ys) ib
    rw [earlier_perm permA] at ca
    rw [earlier_perm permB] at cb
    cases h : p as[i] bs[(bs.take m).length - 1 - i] with
    | false =>
      have pressure := room _ _ h
      have := Nat.le_trans pressure (Nat.add_le_add ca cb)
      omega
    | true => rfl
  unfold exchange align
  rw [List.countP_append]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  exact Nat.le_of_eq (lp.symm.trans all.symm)

theorem pairing_iff {r : Rank X} {s : Rank Y} {p : X → Y → Bool} (closed : Closed r s p)
    {xs : List X} {ys : List Y} (len : xs.length = ys.length) (m : Nat) :
    (∃ ps, Pairing xs ys ps ∧ m ≤ ps.countP (Accepts p)) ↔
      m ≤ xs.length ∧ Room r s p xs ys m := by
  constructor
  · rintro ⟨ps,pair,h⟩
    have length := pair.1.length_eq
    rw [List.length_map] at length
    refine ⟨Nat.le_trans h (Nat.le_trans List.countP_le_length (Nat.le_of_eq length)),?_⟩
    intro x y bad
    rw [← earlier_perm pair.1,← earlier_perm pair.2]
    exact Nat.le_trans h (cut_bound closed ps x y bad)
  · rintro ⟨size,room⟩
    exact ⟨_,exchange_perm r s m len,enough len size room⟩

end Delegation.Matching
