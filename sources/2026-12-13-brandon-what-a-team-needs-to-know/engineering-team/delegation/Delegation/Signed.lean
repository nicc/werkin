import Delegation.Monitor

/-!
Use a moving origin. In one round a signed target may travel up or
down by s. Move the origin down by s to obtain increments in [0,2s].
The change of coordinates also works for arbitrary hidden monitor state.
-/
namespace Delegation.Rounds.Live

structure Sensor (S : Type) where
  read : S → List Int
  update : S → List Bool → S
  estimate : S → Int

def answers (x : Int) (qs : List Int) := qs.map fun q => decide (q ≤ x)

variable {S : Type}

def Tracks (m : Sensor S) (t a s : Nat) : Nat → S → Int → Prop
  | 0,z,x => x ≤ m.estimate z + t ∧ m.estimate z ≤ x + t
  | r+1,z,x =>
    x ≤ m.estimate z + t ∧ m.estimate z ≤ x + t ∧ (m.read z).length ≤ a ∧
    ∀ y, x - s ≤ y → y ≤ x + s → Tracks m t a s r (m.update z (answers x (m.read z))) y

def incline (s : Nat) (m : Monitor S) : Sensor (Int × S) where
  read z := (m.read z.2).map (fun q : Nat => z.1 + q)
  update z b := (z.1 - s,m.update z.2 b)
  estimate z := z.1 + m.estimate z.2

theorem safe_to_tracks {m : Monitor S} {t a s r : Nat} {z : S} {x : Nat}
    (h : Safe m t a (2*s) r z x) (u : Int) :
    Tracks (incline s m) t a s r (u,z) (u+x) := by
  induction r generalizing x z u with
  | zero => simp only [Safe] at h; simp only [Tracks,incline]; omega
  | succ r ih =>
    rw [Safe] at h
    obtain ⟨l,b,len,k⟩ := h
    simp only [Tracks,incline,List.length_map]
    refine ⟨by omega,by omega,len,?_⟩
    intro y lo hi
    have eq : answers (u+x) ((m.read z).map (fun q : Nat => u+q)) = raw x (m.read z) := by
      simp only [answers,raw,List.map_map]
      apply List.map_congr_left
      intro q _
      simp [Function.comp_def]
    rw [eq]
    have out := ih (k (y-(u-s)).toNat (by omega) (by omega)) (u-s)
    rwa [show u - ↑s + ↑(y-(u-s)).toNat = y by omega] at out

def rebase (s : Nat) (m : Sensor S) : Monitor (Int × S) where
  read z := (m.read z.2).map (fun q => (q-z.1).toNat)
  update z b := (z.1-s,m.update z.2 b)
  estimate z := (m.estimate z.2-z.1).toNat

theorem tracks_to_safe {m : Sensor S} {t a s r : Nat} {z : S} {x : Nat} {u : Int}
    (h : Tracks m t a s r z (u+x)) :
    Safe (rebase s m) t a (2*s) r (u,z) x := by
  induction r generalizing x z u with
  | zero => simp only [Tracks] at h; simp only [Safe,rebase]; omega
  | succ r ih =>
    rw [Tracks] at h
    obtain ⟨l,b,len,k⟩ := h
    simp only [Safe,rebase,List.length_map]
    refine ⟨by omega,by omega,len,?_⟩
    intro y lo hi
    have eq : raw x ((m.read z).map (fun q => (q-u).toNat)) = answers (u+x) (m.read z) := by
      simp only [answers,raw,List.map_map]
      apply List.map_congr_left
      intro q _
      rw [Bool.eq_iff_iff]; simp only [Function.comp_def,decide_eq_true_eq]
      omega
    rw [eq]
    exact ih (k (u-s+y) (by omega) (by omega))

def Sustainable (t a s : Nat) (low : Int) (n : Nat) :=
  ∃ (S : Type) (m : Sensor S) (z : S),
    ∀ x, low ≤ x → x < low+n → ∀ r, Tracks m t a s r z x

theorem translation (t a s : Nat) (low : Int) (n : Nat) :
    Sustainable t a s low n ↔ Forever t a (2*s) 0 n := by
  constructor
  · rintro ⟨S,m,z,h⟩
    exact ⟨_,rebase s m,(low,z),fun x _ hi r =>
      tracks_to_safe (h (low+x) (by omega) (by omega) r)⟩
  · rintro ⟨S,m,z,h⟩
    refine ⟨_,incline s m,(low,z),?_⟩
    intro x lo hi r
    have ok := safe_to_tracks (h (x-low).toNat (Nat.zero_le _) (by omega) r) low
    rwa [show low + ↑(x-low).toNat = x by omega] at ok

theorem signed_frontier {t a s n : Nat} {low : Int} (pos : 0 < a) (live : 0 < n) :
    Sustainable t a s low n ↔ n ≤ 2*t+1 ∧ (a+1)*(2*s) ≤ a*(2*t+1) := by
  rw [translation,all_time pos live]

theorem binary_frontier (s t : Nat) (low : Int) :
    Sustainable t 1 s low 1 ↔ 2*s ≤ t := by
  rw [translation,one_bit]

theorem vanishing (low : Int) : ¬ Sustainable 1 1 1 low 1 := by
  rw [binary_frontier]; decide

end Delegation.Rounds.Live
