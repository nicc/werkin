import Delegation.First

/-!
An actor sees selected flags. In a round it can remember its whole
view and all previous public discussion. Every actor can speak in
parallel with an unrestricted alphabet. The complete public record,
including any choice of who speaks, must agree on inputs with the
same published outcome.
-/
namespace Delegation.First

abbrev Protocol (I M : Type) := Nat → I → Run → M

variable {I M : Type}

structure Staff (I : Type) where
  people : List I
  view : I → Run

def Sees (v x y : Run) := ∀ j, v j = true → x j = y j

def Has (v : Run) (k e : Nat) := ∀ j, k ≤ j → j < e → v j = true

variable (s : Staff I) (p : Protocol I M)

def Same (t : Nat) (x y : Run) :=
  ∀ r, r < t → ∀ i, i ∈ s.people → p r i x = p r i y

def Local (d : Nat) :=
  ∀ r, r < d → ∀ i, i ∈ s.people → ∀ x y,
    Sees (s.view i) x y → Same s p r x y → p r i x = p r i y

def Private (n d : Nat) :=
  ∀ x y, first n x = first n y → Same s p d x y

def Solves (n d : Nat) :=
  ∀ x y, Same s p d x y → first n x = first n y

def Blind (t k : Nat) := ∀ x y, Clear x k → Clear y k → Same s p t x y

variable {s p} {t n d k j : Nat}

theorem unseen {v : Run} (h : v j = false) (x : Run) : Sees v x (failAt j x) := by
  intro i l
  by_cases e : i = j
  · simp [e,h] at l
  · simp [failAt,e]

theorem no_signal (loc : Local s p d) (discreet : Private s p n d)
    (early : Blind s p t k) (lt : t < d) {i : I} (mem : i ∈ s.people)
    (lo : k ≤ j) (hi : j < n) (gap : s.view i j = false)
    {x y : Run} (l : Clear x j) (r : Clear y j) :
    p t i x = p t i y := by
  have silent (z : Run) (a : Clear z j) : p t i z = p t i (failAt j z) :=
    loc _ lt i mem z _ (unseen gap z)
      (early _ _ (shorter a lo) (hidden lo (shorter a lo)))
  exact (silent x l).trans ((discreet _ _
    ((changed hi l).trans (changed hi r).symm) t lt i mem).trans (silent y r).symm)

theorem one_round {e : Nat} (loc : Local s p d) (discreet : Private s p n d)
    (early : Blind s p t k) (lt : t < d) (le : k ≤ e) (endpt : e ≤ n)
    (gap : ∀ i, i ∈ s.people → e < n → ∃ j, k ≤ j ∧ j ≤ e ∧ s.view i j = false) :
    Blind s p (t+1) e := by
  intro x y xl yr
  by_cases last : e = n
  · subst e
    have eq := (none_iff.mpr xl).trans (none_iff.mpr yr).symm
    exact fun r h => discreet _ _ eq r (by omega)
  intro r u i mem
  by_cases a : r < t
  · exact early _ _ (shorter xl le) (shorter yr le) r a i mem
  have b : r = t := by omega
  subst r
  obtain ⟨j,lo,hi,missing⟩ := gap i mem (by omega)
  exact no_signal loc discreet early lt mem lo (by omega) missing
    (shorter xl hi) (shorter yr hi)

theorem bound (done : Solves s p n d) (b : Blind s p d k) : n ≤ k := by
  by_cases low : k < n
  · have h : Clear ok k := fun _ _ => rfl
    have eq := done _ _ (b _ _ h (hidden (j := k) (Nat.le_refl _) h))
    rw [all_ok,changed low h] at eq
    omega
  · omega

end Delegation.First
